#!/usr/bin/env bash
# Compare the solution of one registry entry with its statement file (`make comparator`), as the Palomar
# registry does: `lake comparator` of the toolchain, with its two bundled independent kernels.
#
#   bash tools/comparator.sh [palomar/<entry>/comparator.json [options of lake comparator]]
set -euo pipefail
cd "$(dirname "$0")/.."
source=${1:-palomar/limiting-law/comparator.json}
prefix=$(lean --print-prefix)
for tool in bwrap lake python3 "$prefix/bin/nanoda_bin" "$prefix/bin/con-ron"; do
  command -v "$tool" >/dev/null || { echo "error: $tool is missing" >&2; exit 1; }
done
config=$(mktemp "${TMPDIR:-/tmp}/comparator.XXXXXX")
trap 'rm -f "$config"' EXIT
# The registry registers the kernels itself and does not read them from the entry's own file.
python3 - "$source" "$config" "$prefix" <<'PY'
import json, sys
source, target, prefix = sys.argv[1:]
config = json.load(open(source))
config.pop("enable_nanoda", None)
config["external_kernels"] = {"nanoda": [f"{prefix}/bin/nanoda_bin"], "con-ron": [f"{prefix}/bin/con-ron"]}
json.dump(config, open(target, "w"), indent=2)
PY
lake comparator --config "$config" "${@:2}"
