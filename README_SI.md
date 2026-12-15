# Online Resource 1

Two stability thresholds for enzyme order in substrate cycles

Journal of Mathematical Chemistry

Chan Ho Park, corresponding author

Department of Chemistry, Sejong University, Seoul 05006, Republic of Korea

chanho@sju.ac.kr

## Contents

The proof objects concern the linear mode equations in Section 2. The derivation of the equations from the chemical reaction scheme is in the article. There is no experimental dataset.

| Article | Declaration in CyclicDualPhos.Q8 | Source under lean/CyclicDualPhos |
|---|---|---|
| Theorem 1 | protected_order | Q8Protect.lean |
| Theorem 2 | orientation_threshold | Q8Threshold.lean |
| Corollary 3 | return_scale | Q8Conclusion.lean |

Start with Q8Model.lean. A sign word describes the first use of each enzyme, with opposite signs on the second traversal. Q8Physical and Q8Transfer recover the finite mode equation. Q8Gain through Q8Protect control all words. Q8Alternate and Q8Scale treat the comparison and the infimum. Q8Runs through Q8Conclusion construct the growing root. The intermediate scale_of_local_root takes an extra input. The final return_scale uses physical_branch and has no such input.

The files under lean/ComparatorChallenges are targets for statement comparison. Their placeholder bodies do not enter the proof build. The audit directory includes excerpts of recorded comparisons using Lean and nanoda, the comparison settings, and the axiom report. The local build does not repeat the separate kernel comparisons.

Q8High bounds scaled frequencies using three runs. Q8Resonances checks all limiting branches. Q8Limits and Q8Threshold join these arguments. The second theorem covers strict inequalities for two words only. The frequency limits of particular witnesses are outside its exported conclusion. Corollary 3 is certified by the original alternating versus grouped proof at 8/m. The article gives a different argument using 1/m and the two grouped orders. Only the existential bound is common to both.

## Replay

Use a POSIX environment with Bash, Python 3.10 or later, and Lean via elan. The package pins Lean and Mathlib to v4.36.0. Run `bash reproduce.sh --lean` in the extracted directory. To check integrity alone, use `bash reproduce.sh`. SHA256SUMS covers every other archive member. For a fresh installation, provision the pinned libraries and Mathlib cache with Lake first. Installing dependencies can require network access. The three declarations use only propositional extensionality, classical choice and quotient soundness.
