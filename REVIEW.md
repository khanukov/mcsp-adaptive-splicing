# Review of scope and related work

14 December 2026 · Preprint v1.0.2

## Assessment

The contributions examined here are the local use of marginals only for records shorter than their projections, the resulting aligned-row construction, and the explicit lower-tail theorem in a model with independent input and work heads. The combination yields a superlinear bound even for the polylogarithmic threshold (log₂ N)⁷. This parameter regime is particularly informative because the exponential-threshold theorem alone says nothing about it.

The claim is limited to exact recognition with one read-only one-way input and one two-way binary work tape. The binary-order theorem improves the elementary bound of version 0.2.0 by a factor of order n² for fixed positive μ and n log n at S = n⁷. The earlier bound remains available for arbitrary address permutations. The measured quantity is the shortest accepting time on a YES input. Neither a uniform distribution over YES nor a single hard input common to all machines is asserted.

## Comparisons

| Source | Result or method | Relation to this proof |
|---|---|---|
| [Cheraghchi, Hirahara, Myrisiotis and Yoshida, STACS 2021](https://doi.org/10.4230/LIPIcs.STACS.2021.23), Theorem 16 | Separate one-way input. Excludes randomized two-sided-error time N^(2(μ′−o(1))) for 1/2 < μ′ < μ < 1 with short oracle queries. | The exponent 1+μ is larger than 2μ for every fixed μ < 1. The present proof covers exact acceptance. Their error and oracle guarantees are separate strengths. |
| [CHMY full version](https://eccc.weizmann.ac.il/report/2020/103/revision/1/download/), Lemma 19 and Theorem 31 | Decomposition into read-once branching programs and a local k-wise independent generator. Corollary 39 uses a generator fooling all components with sufficiently small error. | Here donors match one local record each. Their projections can be combined into distinct accepted inputs. Only records with price below projection size need a marginal bound. |
| [Quantavane, Theorem A](https://quantavane.com/results/new/one-tape-mcsp-lower-bound/). Theorem dated 21 November 2026. Announcement dated 12 December 2026. | The announcement reports an N^(1+μ) time lower bound for each fixed 0 < μ < 1 on nondeterministic machines whose only tape initially holds the input. It describes the circuit assumptions as hypotheses of the Lean statements. | At S = ⌊2^(μn)⌋ the reported bound is larger by a logarithmic factor. The model here permits independent input and work heads, so the reported bound does not directly imply ours. We compare the statements in the announcement and make no claim of priority. |
| [McKay, Murray and Williams, STOC 2019](https://doi.org/10.1145/3313276.3316396), as discussed in CHMY Appendix A | Hardness magnification relates certain lower bounds at small thresholds to major separations. | Our exponent 1+μ approaches one as μ approaches zero. We do not obtain the required threshold-independent exponent gap. |

## What to review independently

1. Check that the target model matches the intended theorem. The work tape is semi-infinite with reflection, and the input sees a persistent end marker. No simulation of a different machine convention is part of the proof.
2. Check the handling of stalled observations at task changes, the agreement of the consumed sets, and the independence of choices of donors. In particular a record includes the current input symbol.
3. Check the counting order. The probability bound refers to an unconditioned fixed projection. The set of fast seeds may depend on the machine. Rarity is summed by color and code length.
4. Check the distinction between uniformity on K rows and full KP-wise independence, and between fixed-seed wiring and a circuit taking the seed as input.
5. Compare the input model and parameter range with those of any subsequent full manuscript. Lean checks the formal statements and proofs. Evaluating novelty and priority requires independent comparison with the literature.
