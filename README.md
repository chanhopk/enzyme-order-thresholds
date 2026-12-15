# Two stability thresholds for enzyme order in substrate cycles (Software and Verification Archive)

Uniform protection for all paired orders. Matched inventory reversal and the order of its contrast infimum. The formal statements begin with the linear mode equations. The kinetic differentiation is given in the article. The prescribed reference rates are essential to the stated scope.

## Reproduction

Run `bash reproduce.sh` in the extracted directory. See [the supplement](README_SI.md) for the separate Lean build and the pinned dependencies. The statement-only challenges are comparison inputs. They are excluded from the proof library. The exported axiom report lists 3 declarations.

## Main results

- Theorem 1 — [`CyclicDualPhos.Q8.protected_order`](lean/CyclicDualPhos/Q8Protect.lean)
- Theorem 2 — [`CyclicDualPhos.Q8.orientation_threshold`](lean/CyclicDualPhos/Q8Threshold.lean)
- Corollary 3 — [`CyclicDualPhos.Q8.return_scale`](lean/CyclicDualPhos/Q8Conclusion.lean)
