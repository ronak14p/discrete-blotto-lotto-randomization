# How concentrated can a secure Blotto lottery be?

Ronak Patel, Avon Labs · Version 1.0.0

[Paper](main.pdf) · [Source](main.tex) · [Lean proofs](Blotto.lean) · [Exact verifier](verify.py)

Two integer battlefields have values a and 1 with 0 < a ≤ 1. The larger army wins ties. For each security target v the sharp mass in k windows of length one plus the budget gap is the kth iterate from zero of t ↦ min(1, 1−v+at). For N tickets round down to multiples of 1/N at every step. A single separated lottery attains every bound. See the paper for feasibility, arbitrary menus, entropy, exact denominators and counterexamples.

For the full menu with b = 4, d = 1 and a = 2/3, the packing number is m = 3. Rounding the unrestricted value 10/19 down to the payoff lattice fails for N = 1, 2 by support alone. It succeeds for N = 3 through 6. **Seven is the smallest N ≥ m where rounding fails in this game.** The exact value is 10/21 and the rounded bound is 11/21. The verifier reads the table in the manuscript and exhausts all ticket multisets for N = 1 through 25. Only multiples of 19 attain 10/19.

## Reproduction

Use Bash with Lean 4.33.1 and the pinned Mathlib v4.33.1 packages already built in the local Lake cache. The local .lake/packages symlink points to that cache and is excluded from the release. On a fresh offline checkout link .lake/packages to a matching populated cache first. The manifest pins the dependencies.

```sh
sha256sum -c SHA256SUMS.txt
source env.sh
nice -n 15 lake build --offline
nice -n 15 python3 verify.py
nice -n 15 tectonic -C main.tex
```

Tectonic needs its cached LaTeX resources. Run checksums before rebuilding the PDF because output bytes may vary. The original build and axiom output are in [lean_check.log](lean_check.log). Python uses only standard-library integers and fractions. It checks both sides of the raw payoff matrix and exhaustively enumerates small ticket multisets. The paper specifies the grids.

The Lean results cover rational window inequalities and tail recurrences. See the formal coverage table for the boundary between machine proofs and written arguments. An independent referee review and revision check were completed with zero blockers.

Code and documentation use MIT. The manuscript and PDF use CC-BY-4.0. See [LICENSE](LICENSE).
