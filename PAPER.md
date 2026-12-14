> **Historical proposal, v0.1.0.** The [v1.0.0 preprint](paper.pdf) proves both headline time bounds for binary order using aligned rows. This older bilinear-rank construction and its claim of optimal full independence remain outside the Lean proof. See the [proof map](README.md).

# Time lower bounds for MCSP at small circuit-size thresholds via adaptive splicing

Dmitry Khanukov • Research draft • 14 December 2026

## Abstract

A machine has a one-way input and one two-way work tape. If its accepted set has sublinear log cardinality and contains an exactly k-wise uniform source with k growing faster than log N, we derive a time lower bound of order Nk/log N. We bound the lower tail of the shortest accepting time directly. This avoids conditioning the source on fast computations. For truth tables of length N = 2ⁿ and size threshold S = ⌊N^μ⌋, 0 < μ < 1 fixed, the resulting bound is Ω(NS/n). At S = n⁷ it is Ω(Nn⁵ log n). The construction uses the classical linear bilinear rank theorem. All logarithms are binary.

## 1. Finite theorem

Fix a finite control, a blank binary tape on the nonnegative integers and two heads starting at zero. Each step sees the current input symbol (end marker forever after N) and work bit, writes at the old work head, changes state and moves the work head by at most one with reflection at zero. The input head stays or advances one. A finite transition relation allows nondeterminism. Acceptance means a finite accepting run. Let A be the set accepted at length N and t the minimum accepting time, infinite off A. Replace acceptance by draining the unread input and accepting on the end marker. This preserves A and adds at most N+1 steps. Write q for the bit width of the new state, at least one.

Let X be **any** distribution on N bits uniform on every fixed set of at most k coordinates. For integer cutoff L ≥ 0 put T = L+N+1, w = ⌈log(T+N+2)⌉. Take 1 ≤ b,k ≤ N and integer d ≥ 1. If

$$
\Pr[t(X)\le L]>2^{-d},
$$

then A contains a product over disjoint coordinate sets of size at most k whose log cardinality is at least

$$
N-(10w+2q+6+d)(1+T/b+N/k)-2bN/k. \qquad (1)
$$

### Decomposition

For each fast support word choose one drained shortest-original witness. For each offset o from 0 to b−1 assign work cell h to region ⌊(h+o)/b⌋. Each traversed edge changes region for exactly one offset. Choose an offset minimizing crossings **for this word**, breaking ties by least offset. There are at most T/b crossings. Assign steps by old work cell. In each region cut its chronological subsequence after every kth consumption if another local step remains. Consumption means advancing from an input position below N. Each bit is consumed once. Thus there are at most N/k cuts, even if the last chunk consumes nothing. Splitting the global run into maximal contiguous visits to one chunk gives V ≤ 1+T/b+N/k visits.

Index a chunk by offset, region and local ordinal starting at zero. There are at most b(T+1)(N+1) ≤ 2^(3w) indices. Its record contains the ordered global time intervals of its visits and, at both endpoints, state, both head positions and current input symbol. Two flags mark a preceding or following chunk of the same region. Each flagged side includes a padded b-bit region snapshot at that side. A visit from input position p to p′ consumes exactly [p,p′) intersected with [0,N). Thus a record fixes its coordinate set I.

### Compatibility

Fix a realized tuple. For each active index independently select any fast donor with the same record there. Copy its bits on I into y. These sets partition the input. Replay donor visits in the original global order. The public state and heads agree at every join. For each region the first visit sees blanks. Consecutive local visits in the same chunk share a donor and other regions cannot write here. Across chunks the two recorded snapshots agree because they agree in the original tuple. This also covers a step leaving the region since its write precedes the move.

Within a visit every input read below p′ is copied unless already beyond the end. If p′ < N, the later visit consuming p′ starts there, since leaving p′ would consume it. Its recorded start symbol agrees with this visit’s end symbol in the tuple. Hence y agrees even for arbitrarily many visits that stall on that symbol. All reads beyond the input return the end marker. Induction on steps now permits every donor instruction, including any nondeterministic choice. The final state accepts. Distinct projection choices give distinct words, so the product size is exactly the product of projection counts.

### Counting rare records

For fixed index and active record r let B be its set of donor projections. With v visits and f flags set, the code length is

$$
c(r)=w+2+v(6w+2q+4)+bf.
$$

Encode v and the flags first, then fixed-width endpoints and snapshots. The header determines the length. Hence at each index the sum of 2^(-c) is at most one by disjoint binary prefix cylinders. Call the record bad if |B| < 2^(|I|−c−3w−d). Its occurrence implies X restricted to the **fixed** I lies in B, an event of unconditional probability |B|/2^|I|. Summing over bad records and indices costs at most 2^(-d). Some fast word therefore avoids them all. Sum the good log bounds, using at most V records, V visits and twice as many flags as cuts. This proves (1). No independence among records is required.

## 2. Lower tail

Suppose log |A| = o(N) with A nonempty and k/log N → ∞. Set b = ⌊k/32⌋ ≥ k/64 eventually, d = ⌈log N⌉ and L = ⌊Nk/(10000 log N)⌋. Then T ≤ 2N² eventually, so the coefficient in (1) is at most 32 log N for every sufficiently large N for a fixed machine. The snapshot loss is at most N/16. The L term costs at most 2048N/10000 and the other losses are o(N). This contradicts sparsity whenever the premise holds. Consequently

$$
\Pr[t(X)\le L]\le 1/N.
$$

For an accepted source this implies both the expectation and maximum lower bounds. The probability is over the source, never over internal coins.

## 3. Circuits and independence

Use AND, OR and NOT gates of fan-in at most two with unrestricted fan-out. Input wires cost zero. Constants and XOR have constant cost. A topological description gives at most (S+1)(n+S+2)[3(n+S+2)²]^S descriptions by allowing two pointers per gate and an output pointer. Hence both thresholds in the abstract give log |A| = o(N) for exact MCSP.

Identify addresses with F = GF(2ⁿ) in a polynomial basis. Choose k uniform independent field coefficients and output a fixed nonzero binary linear functional ℓ of the degree-below-k polynomial at each address. At any h ≤ k distinct addresses the first h columns form a Vandermonde matrix of nonzero determinant. Conditional on remaining coefficients the evaluations are uniform in F^h. Each functional fiber has size 2^(n−1), giving exact uniform bits.

A polynomial-basis multiplier uses n² bit products followed by diagonal XORs and a fixed binary reduction matrix of dimensions n by 2n−1. Thus Horner alone costs O(kn²). Taking k a small constant times S/n² rounded down gives Ω(NS/n³) in both regimes without any rank theorem.

For the sharper construction let m = ⌈√k⌉, pad coefficients to m², and compute uᵢ = xⁱ and vⱼ = (xᵐ)ʲ for 0 ≤ i,j < m by O(m) multiplications including xᵐ. By [CE, Theorem 1] write field multiplication as a sum of R = O(n) terms cᵣ Aᵣ(u) Bᵣ(v) with binary linear forms. Distributing and applying ℓ gives the Boolean output

$$
\bigoplus_{r,j} B_r(v_j)\land
\left(\bigoplus_i \ell(a_{jm+i}c_r) A_r(u_i)\right).
$$

For a fixed seed each inner matrix is constant wiring. For m ≥ 4 split its columns into groups of width ⌊log m⌋. Generate every subset XOR in each group using at most m gates up to constant factors by deleting one selected bit recursively. Each row combines one wire per group. This costs O(m²/log m) per matrix. Small m costs a constant. Forms cost O(Rnm), final products and sums O(Rm). Overall size is

$$
O(n^2\sqrt{k}+nk/\log(2+k)).
$$

For S = ⌊N^μ⌋ take k = ⌊εS⌋. The first term is o(S), the second O(εS/μ). For S = n⁷ take k = ⌊εn⁶ log n⌋. The first term is O(n⁵√log n), the second O(εn⁷). Choose ε sufficiently small in each case. Section 2 now gives both bounds, even for shortest accepting paths on all but at most 1/N of the seed mass.

## 4. Sharpness and scope

Uniform projection implies k ≤ log |A|. On the support, parity characters of subsets of size at most h = ⌊k/2⌋ are orthonormal under X since distinct characters multiply to a nonempty parity of size at most k. Dimension gives |A| ≥ binomial(N,h) ≥ (N/h)^h by the product formula. The preliminary counting bound gives log(N/k) = Ω(n) in both regimes for fixed μ. Hence k = O(S log(n+S)/n) for k ≥ 2, matching both choices. This limits exact independence, without an upper bound on deterministic time.

The exponential result only excludes O(N^1.01) for μ > 0.01. Magnification requires a sufficiently small threshold depending on an unknown polynomial degree [CHMY, Appendix A]. No separation of P and NP follows.

## References

- [CHMY] Cheraghchi, Hirahara, Myrisiotis and Yoshida. [One-Tape Turing Machine and Branching Program Lower Bounds for MCSP](https://eccc.weizmann.ac.il/report/2020/103/revision/1/download/), STACS 2021.
- [CE] Couveignes and Ezome. [The Equivariant Complexity of Multiplication in Finite Field Extensions](https://arxiv.org/pdf/2110.13763), Theorem 1, p. 8, surveying the classical linear bound.
- [MMW] McKay, Murray and Williams. [Weak Lower Bounds on Resource-Bounded Compression Imply Strong Separations of Complexity Classes](https://doi.org/10.1145/3313276.3316396), STOC 2019.

See REVIEW.md for related work and limitations. Historical research draft. See the current preprint for the proof and AI disclosure.
