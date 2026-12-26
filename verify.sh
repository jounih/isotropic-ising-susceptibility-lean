#!/usr/bin/env bash
set -euo pipefail
lake build Verify
ulimit -s 65520 || true
lake env leanchecker --fresh PakPrimes.IsingSiteSumBridge
echo "PASS: PakPrimes.IsingSiteSumBridge replayed cleanly from Init."
