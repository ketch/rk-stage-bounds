#!/usr/bin/env bash
set -euo pipefail

# Judge one record's Solution against its Challenge the way Palomar does: with
# the `lake comparator` that ships in this project's own toolchain, replaying
# the proof through Lean's kernel and the toolchain's bundled independent
# kernels (NanoDa and con-ron). Nothing is built from a pin; everything that
# judges comes from `lean-toolchain`, which Palomar requires to be v4.35.0-rc2
# or later.
#
# Usage: verify-comparator.sh CONFIG
# CONFIG is the Comparator configuration of one record, given relative to the
# repository root or as an absolute path:
#   Palomar/Butcher/comparator.json
#   Palomar/OrderNine/comparator.json
# There is no default: the repository holds two records, and each is judged by
# its own run.
usage() {
  echo "usage: $0 CONFIG" >&2
  echo "  CONFIG is Palomar/Butcher/comparator.json or Palomar/OrderNine/comparator.json" >&2
}
if [ "$#" -ne 1 ]; then
  usage
  exit 2
fi
repository_root=$(cd "$(dirname "$0")/.." && pwd)
cd "$repository_root"
source_config=$1
if [ ! -f "$source_config" ]; then
  echo "error: Comparator config $source_config not found" >&2
  exit 2
fi

for required_command in bwrap lake lean python3; do
  if ! command -v "$required_command" >/dev/null 2>&1; then
    echo "error: $required_command is required to run lake comparator" >&2
    exit 1
  fi
done

toolchain=$(tr -d '[:space:]' < lean-toolchain)
prefix=$(lean --print-prefix)
for tool in lake leanexport leanchecker nanoda_bin con-ron; do
  if [ ! -x "$prefix/bin/$tool" ]; then
    echo "error: toolchain $toolchain does not bundle $tool" >&2
    echo "Palomar requires leanprover/lean4:v4.35.0-rc2 or later" >&2
    exit 1
  fi
done

# Palomar ignores `enable_nanoda` and rejects `external_kernels` in a submitted
# comparator.json: it registers the toolchain's bundled kernels itself. This
# generated copy does the same, so the local check judges as the registry does.
config=$(mktemp "${TMPDIR:-/tmp}/palomar-comparator.XXXXXX")
trap 'rm -f "$config"' EXIT
python3 - "$source_config" "$config" "$prefix" <<'PY'
import json
import pathlib
import sys

source, destination, prefix = sys.argv[1:]
try:
    config = json.loads(pathlib.Path(source).read_text(encoding="utf-8"))
except (OSError, UnicodeError, json.JSONDecodeError) as error:
    print(f"error: cannot read valid Comparator config {source}: {error}", file=sys.stderr)
    raise SystemExit(1)
if not isinstance(config, dict):
    print(f"error: {source} must contain one JSON object", file=sys.stderr)
    raise SystemExit(1)
if "external_kernels" in config:
    print(f"error: {source}: external_kernels is not a submitter field; Palomar rejects it", file=sys.stderr)
    raise SystemExit(1)
config.pop("enable_nanoda", None)
config["external_kernels"] = {
    "nanoda": [f"{prefix}/bin/nanoda_bin"],
    "con-ron": [f"{prefix}/bin/con-ron"],
}
pathlib.Path(destination).write_text(json.dumps(config, indent=2) + "\n", encoding="utf-8")
PY

lake exe cache get
lake comparator --config "$config"
