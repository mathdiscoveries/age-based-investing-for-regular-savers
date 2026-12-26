# Status of the formalization

**Open barriers: 0 of 11 compared theorems. Results assumed from the literature: 0.**

Every theorem listed in `comparator.json` is proved in the library `AgeBasedAllocationDominatedRegularSaver` with 0
`sorry`, 0 `native_decide` and only the axioms `propext`, `Classical.choice` and `Quot.sound`.
`Challenge.lean` states the 11 theorems with 11 intentional `sorry` placeholders.

The compared theorems are in `AgeBasedAllocationDominatedRegularSaver/Main.lean`. The table names the modules with the
main steps of each proof.

| # | Compared theorem | Status | Modules |
|---|---|---|---|
| 1 | `age_rule_classification` | proved | `ActiveShift`, `CashStock`, `Verification`, `Classification` |
| 2 | `ageRule_characterization` | proved | `Paths`, `Policies` |
| 3 | `maxBalance_characterization` | proved | `MaxBalance` |
| 4 | `two_date_shift_dominates` | proved | `Shift`, `Returns` |
| 5 | `exists_active_shift` | proved | `ActiveShift`, `Classification` |
| 6 | `glide_path_replacement` | proved | `Variance`, `Corollaries` |
| 7 | `constant_share_replacement` | proved | `Variance`, `Corollaries` |
| 8 | `glide_path_variance_example` | proved | `TwoPoint`, `Corollaries` |
| 9 | `two_date_classification` | proved | `Classification` |
| 10 | `three_dates_needed` | proved | `Classification` |
| 11 | `exchangeable_returns_replacements` | proved | `Returns`, `Replacements` |

Every part of the informal statement is covered: the main claim, Theorems 1, 2 and 3, the Corollary
with its variance formulas and numerical example, Proposition 4 and the description of the number b.
