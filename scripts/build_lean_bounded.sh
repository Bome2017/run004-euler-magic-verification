#!/usr/bin/env bash
# Build every shipped Lean module without allowing Lake to fan out over all
# 27 order-243 row certificates at once. Lake 5.0.0 has no job-count CLI
# option, so this script presents at most two not-yet-built module targets to
# one Lake invocation. All shared dependencies are built first, one at a time.

set -euo pipefail

jobs="${1:-2}"
if [[ "$jobs" != "1" && "$jobs" != "2" ]]; then
  echo "usage: $0 [1|2]" >&2
  exit 2
fi

build_one() {
  lake build "+$1"
}

# Topological order for all non-row modules needed before the independent
# order-243 rows. Each invocation has exactly one not-yet-built root target.
pre_rows=(
  EulerSpectrum
  EulerKronecker
  EulerKroneckerProduct
  EulerProperCert
  EulerProperCertFuel
  EulerOrder9General
  EulerOrder9
  EulerOrder9Instance
  EulerOrder27General
  EulerOrder27
  EulerOrder81Cert
  EulerOrder81
  EulerThreePow
  EulerOrder243Cert
  EulerOrder243Def
)

for module in "${pre_rows[@]}"; do
  build_one "$module"
done

rows=()
for i in {0..26}; do
  rows+=("EulerOrder243Rows$i")
done

if [[ "$jobs" == "1" ]]; then
  for module in "${rows[@]}"; do
    build_one "$module"
  done
else
  for ((i = 0; i < ${#rows[@]}; i += 2)); do
    if ((i + 1 < ${#rows[@]})); then
      lake build "+${rows[i]}" "+${rows[i + 1]}"
    else
      build_one "${rows[i]}"
    fi
  done
fi

for module in EulerOrder243Rows EulerOrder243 AxiomTrace; do
  build_one "$module"
done

# Fail rather than start an overlooked build: the configured default target
# must now be completely up to date.
lake --no-build build
