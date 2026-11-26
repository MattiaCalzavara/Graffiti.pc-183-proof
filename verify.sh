#!/usr/bin/env bash
# Recheck the proof with Lean and the independent Nanoda checker.
set -euo pipefail
cd -- "$(dirname -- "$0")"

lake build --wfail
lake env leanchecker --fresh -v Graffiti183

config=$(mktemp)
trap 'rm -f -- "$config"' EXIT
cat > "$config" <<'JSON'
{
  "use_stdin": true,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "pp_to_stdout": true,
  "pp_declars": ["Graffiti183.conjecture183", "Graffiti183.Graph.two_vertex_invariants"],
  "pp_options": {"proofs": false},
  "print_success_message": true
}
JSON
lake env leanexport Graffiti183 -- Graffiti183.conjecture183 Graffiti183.Graph.two_vertex_invariants |
  lake env nanoda_bin "$config"
