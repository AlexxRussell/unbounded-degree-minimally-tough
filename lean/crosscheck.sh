#!/usr/bin/env bash
# Optional second kernel. Run after build.sh. Exports the main theorems with leanexport and
# checks the export with nanoda, permitting only the three standard axioms.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
TOOLCHAIN="leanprover--lean4---v4.37.1"
if [ -z "${LEAN_BIN:-}" ]; then
  for h in "${ELAN_HOME:-}" "$HOME/.local/share/left-to-solve/elan"; do
    if [ -n "$h" ] && [ -x "$h/toolchains/$TOOLCHAIN/bin/lean" ]; then LEAN_BIN="$h/toolchains/$TOOLCHAIN/bin"; break; fi
  done
fi
export PATH="${LEAN_BIN:+$LEAN_BIN:}$PATH"
export LEAN_PATH="$PWD/.build"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
leanexport AuditHasanvand -- Hasanvand.hasanvand_conjecture_4_1 \
  Hasanvand.GkFin_properties Hasanvand.minimally_tough_Gk \
  Hasanvand.exact_edge_drop_Gk Hasanvand.minimally_tough_Hk \
  AuditHasanvand.audit_hasanvand_unfolded AuditHasanvand.audit_exact_toughness_Gk \
  AuditHasanvand.audit_exact_edge_drop_Gk AuditHasanvand.audit_k2_params \
  AuditHasanvand.audit_k3_params > "$TMP/export"
cat > "$TMP/config.json" <<JSON
{ "export_file_path": "$TMP/export", "use_stdin": false, "num_threads": 4,
  "stack_size_bytes": 268435456,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true, "nat_extension": true, "string_extension": true,
  "pp_declars": ["Hasanvand.hasanvand_conjecture_4_1", "Hasanvand.minimally_tough_Gk"],
  "pp_to_stdout": true, "print_success_message": true }
JSON
nanoda_bin "$TMP/config.json"
