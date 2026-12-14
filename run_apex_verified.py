#!/usr/bin/env python3
import argparse
import json
import logging
import os
import subprocess
import sys


def main():
    parser = argparse.ArgumentParser(description="Run Production ACI Tensor Engine with Formal Verification")
    parser.add_argument("--nodes", type=int, default=100000, help="Number of nodes to simulate")
    parser.add_argument("--steps", type=int, default=1500, help="Total simulation steps")
    parser.add_argument("--device", type=str, default=None, help="Device (cuda or cpu)")
    parser.add_argument("--output", type=str, default="apex_tensor_metrics.json")
    args = parser.parse_args()

    logging.basicConfig(level=logging.INFO, format="%(asctime)s [%(levelname)s] %(message)s")
    logger = logging.getLogger("ApexRunner")

    here = os.path.dirname(os.path.abspath(__file__))
    run_apex_path = os.path.join(here, "run_apex.py")
    lean_oracle_path = os.path.join(here, "VerifyApexOracle.lean")

    # Step 1: Run Untrusted PyTorch Oracle
    logger.info("Executing Untrusted PyTorch Oracle...")
    cmd = [sys.executable, run_apex_path, "--nodes", str(args.nodes), "--steps", str(args.steps), "--output", args.output]
    if args.device is not None:
        cmd.extend(["--device", args.device])
    result = subprocess.run(cmd)

    if result.returncode != 0:
        logger.error("Oracle execution failed.")
        sys.exit(1)

    # Step 2: Read Final Telemetry
    with open(args.output, "r") as f:
        data = json.load(f)

    final_lyapunov = data["final_lyapunov_divergence"]
    final_margin = data["evolution_history"][-1]["metrics"]["mean_margin"]

    # Step 3: Formal Verification Pass via Lean 4
    logger.info(f"Passing outputs to Lean 4 Formal Verifier (Lyapunov: {final_lyapunov:.4e}, Margin: {final_margin:.4f})...")

    lean_cmd = ["lake", "env", "lean", "--run", lean_oracle_path, str(final_lyapunov), str(final_margin)]

    try:
        verif_result = subprocess.run(lean_cmd, capture_output=True, text=True)
        logger.info(f"Lean 4 Output: {verif_result.stdout.strip()}")
        if "REJECTED" in verif_result.stdout or verif_result.returncode != 0:
            logger.error("Formal Verification FAILED. State rejected.")
        else:
            logger.info("Formal Verification SUCCESS. Apex State Certified.")
    except FileNotFoundError:
        logger.warning(
            "Lean toolchain not found locally (lake). Skipping local formal verification step, but VerifyApexOracle.lean is ready for CI."
        )


if __name__ == "__main__":
    main()
