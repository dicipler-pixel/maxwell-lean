#!/usr/bin/env bash
# Include every source module, even those omitted from the explicit CI list.
set -euo pipefail
cd "$(dirname "$0")/.."
lake env bash -c '
  set -euo pipefail
  while IFS= read -r f; do
    m=${f%.lean}
    m=${m//\//.}
    echo "Checking $m"
    leanchecker "$m"
    echo "PASS $m"
  done < <(find Maxwell -type f -name "*.lean" | LC_ALL=C sort)
'
