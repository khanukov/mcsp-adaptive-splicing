> **Supplementary research notes.** This file preserves earlier derivations, including proposed extensions and instructions from the research handoff. Only the results identified in [the verified manuscript](paper.pdf) and [README](README.md) carry a Lean certificate.

## 1. Notation, model, and exact claims

Throughout, logarithms are base 2 unless \(\ln\) is displayed. \([N]=\{0,\ldots,N-1\}\). A word is a function \([N]\to\{0,1\}\); the same word is a truth table when \(N=2^n\). Write \(X|_I\) for its projection onto a fixed coordinate set \(I\). The source distribution may have repeated seeds mapping to the same word. Its support is the set of distinct positive-probability words; it need not be uniformly distributed on this support.

**Machine convention.** A finite control with a fixed state set \(Q\), distinguished terminal outcomes, a read-only finite input with a right-end symbol, and a separate initially blank Boolean work tape indexed by natural numbers. Both heads start at zero. Each nonterminal transition reads exactly the current input and work symbols, changes the control state, writes at the old work-head position, moves the input head by 0 or +1 and the work head by −1, 0 or +1 (reflecting at zero). Reading at or beyond the input length returns the same right-end symbol. There is no random access, no second writable tape, no oracle and no length-dependent advice in the machine. One transition costs one step. Halted configurations may stutter analytically, but first-halt time is the measured cost. Nondeterminism means a fixed finite relation of legal local instructions; acceptance is existence of a finite accepting path. Use deterministic semantics first if helpful; the local proof below also works for chosen nondeterministic paths.

This matches the operational convention in the pinned source [R1]. CHMY's model uses a separate one-way input and a two-way work tape [R2]. The paper must distinguish it from a machine whose sole tape initially contains the input. A finite fixed tape alphabet can be encoded by a constant-length block per simulated cell; a bi-infinite tape can be folded at the origin onto two tracks on a semi-infinite tape, with a constant number of physical steps per logical move, using a left-end marker and finite state to remember the side. Formally establish both simulation directions as needed before claiming an exact match of model classes. Do not substitute a multi-work-tape or streaming RAM model.

**Circuit convention.** Boolean DAGs over fan-in-two AND/OR and fan-in-one NOT, unbounded fan-out, \(n\) input wires, one output wire, size equal to number of gates. XOR is implementable at constant gate cost. Constants can be produced once from a variable for \(n\ge1\); choosing to permit free constants only changes the elementary circuit estimates by an additive constant. Specify one convention in Lean and paper, including size-zero circuits. Circuit structure may depend on \(n\) and the fixed seed. This is circuit complexity, not circuit synthesis complexity.

Define

\[
Y_{n,S}=\{x\in\{0,1\}^{2^n}:CC(x)\le S\},\qquad A_N(M)=\{x\in\{0,1\}^N:M\text{ has a finite accepting path on }x\}.
\]

The exact solver satisfies \(A_N(M)=Y_{n,S(n)}\). The generic theorem needs only that the source is contained in \(A_N(M)\). Write \(t_M(x)\) for the shortest accepting time (for deterministic M, its unique accepting time) on accepted words; define \(T_0=\max_{x\in\operatorname{supp}X}t_M(x)\). An ordinary worst-case time bound over all inputs or paths is at least this large. The generic theorem does not require any time bound on rejected inputs, or on accepting paths outside the source.

An exactly \(k\)-wise uniform distribution satisfies

\[
\forall I\subseteq[N],\ |I|\le k,\ \forall a\in\{0,1\}^I:\quad \Pr[X|_I=a]=2^{-|I|}.
\tag{1}
\]

We use a sequence of fixed machines only when making a nonuniform statement explicitly. The asymptotic results here quantify over **one fixed machine M**, so the constants may depend on its fixed state set, never on \(n\) or an unbounded advice string.

## 2. Core result: finite adaptive splicing inequality

### Theorem 2.1 (finite formulation of D2699, D2700)

Let \(N\ge1\), \(1\le k\le N\), \(1\le b\le N\). Let a distribution \(X\) be exactly \(k\)-wise uniform and supported on \(A=A_N(M)\). Suppose every support word has an accepting path of length at most \(T_0\). Normalize the machine as described below and take the integer \(T=T_0+N+1\). Let \(q=\lceil\log_2(\max\{2,|Q'|\})\rceil\), where \(Q'\) is the normalized finite control, and \(w=\lceil\log_2(T+N+2)\rceil\).

Then there is a fixed offset of a partition of the physical work tape into regions of width at most \(b\), and a realized collection of local transcript types whose Cartesian product of input projections is entirely in \(A\), such that

\[
\boxed{\log_2|A|\ \ge\ N-(9w+2q+7)\left(1+\frac{T}{b}+\frac{N}{k}\right)-\frac{2bN}{k}-2.}
\tag{2}
\]

The same right-hand side is a lower bound on the logarithm of the size of at least one such product. The explicit constants are a conservative coding refinement of the original D2699 asymptotic constant; (2) is proposed as a concrete Lean target. An acceptable first formalization may prove (2) with larger absolute coefficients, with no change to the subsequent asymptotic theorem.

### 2.1 Normalize the accepting computation (S1)

Replace the original accepting halt by a finite-control drain state. In that state, leave the work head and work symbol unchanged and move the input head right until it sees the end symbol, then halt accepting. If it was already beyond the end, halt immediately on the next step. Preserve the original reject behavior. This adds at most \(N+1\) transitions to a path and does not change the acceptance set. This is a machine construction, not an external assumption that the input is consumed. It also works if the original machine had passed the end marker.

For every positive-probability word choose one normalized accepting path of length \(t(x)\le T\). The choice is deterministic as a function of that word for the mathematical analysis, for example choose the first shortest legal path under a finite ordering. No efficient computation of this choice is needed. Each of the \(N\) input positions is now consumed once: a transition consumes position \(j\) exactly when its old input head is \(j<N\) and the head advances. Positions at or beyond \(N\) cost no input consumption. The initial input head is zero and the terminal input head is at least \(N\), so there are exactly \(N\) consumed positions. We do not need to pad actual paths to length T; all time coordinates fit into the same finite universe \([0,T]\).

### 2.2 Spatial offset and adaptive local cuts (S2)

For each offset \(o\in\{0,\dots,b-1\}\), assign cell \(h\ge0\) to region

\[
r_o(h)=\lfloor(h+o)/b\rfloor.
\]

Each region has at most b cells, including the truncated region at the left end. A physical edge \(h\leftrightarrow h+1\) crosses a region boundary at exactly one offset modulo b. A stay move (including a reflected move) crosses none. If \(C_o(x)\) counts region changes of the chosen path, then \(\sum_o C_o(x)\le t(x)\le T\). Taking expectations and averaging, fix ONE offset o with

\[
\mathbb E_X C_o(X)\le T/b.\tag{3}
\]

This offset depends on the distribution and the machine but is fixed for all words before any transcript or splice is considered.

Assign each transition to the region of its old work-head position (the cell it can write). In each region list its transitions in chronological order, ignoring time spent elsewhere. This is its local time. Cut this list just after each k-th newly consumed input bit, if at least one later local transition exists. A chunk consists of all local transitions between two such cuts. Chunks need not be contiguous in global time. They each consume at most k bits, and every transition belongs to a unique chunk. A last chunk may consume no bits. Each internal chunk boundary is preceded by k distinct consumed positions in its own preceding chunk. Therefore the total number of local cuts \(J_{\rm cut}(x)\) satisfies

\[
J_{\rm cut}(x)\le\lfloor N/k\rfloor.\tag{4}
\]

Label each global transition by its pair (region number, local chunk number). Break the global path into maximal contiguous intervals with constant label. Denote their number by \(V(x)\). A change of label between two consecutive transitions either is a region change or is caused by a local cut inside the same region. A local cut that occurs across two different visits is already charged by a region change; overcounting it is harmless. Consequently

\[
V(x)\le1+C_o(x)+J_{\rm cut}(x),\qquad \mathbb EV\le1+T/b+N/k.\tag{5}
\]

Each active chunk has at least one interval, so the active count is at most V. All work positions and head positions along chosen paths are ≤ T. Region numbers and chunk numbers fit in the fixed universe \(\mathcal I=\{0,\ldots,T\}\times\{0,\ldots,N\}\), of cardinality \(J=(T+1)(N+1)\). Treat unused indices as absent rather than summing only over a random domain.

### 2.3 Transcript schema

For every index \(i\in\mathcal I\), let \(\tau_i(x)\) be either `Absent` or an active record with:

1. An ordered list of the nonempty global intervals \([a_j,b_j)\) of transitions of that chunk. The endpoints are times in \([0,T]\).
2. At **both** endpoints of every interval: the control state, input head, work head, and current input symbol (including end marker). The end work head may be outside the region. Include the terminal state and its outcome by the state encoding. The actual input tape is never part of a transcript.
3. Two flags indicating whether the first/last local endpoint is an internal chunk boundary in the region. At each flagged endpoint record the entire contents of this region, padded to b bits. These are the pre- and post-chunk local tape snapshots, not snapshots at every visit. At the start of the first chunk the region is blank; after the last chunk no future write or read in the region needs to be matched.

For every possible value t of a transcript, the consumed coordinate set is a deterministic function of t:

\[
I_i(t)=\bigcup_{[a,b)\in t}\bigl([\mathrm{inputHead}(a),\mathrm{inputHead}(b))\cap[N]\bigr).\tag{6}
\]

The absent value yields the empty set. When evaluated on a realized tuple, these sets partition \([N]\), have size ≤ k, and are disjoint. The tuple also determines the global schedule of intervals. **It does not determine all the input bits in its consumed sets.** Recording those bits would destroy the entropy argument.

### 2.4 Pointwise product splicing (S3 — critical proof)

For fixed i and positive-probability value t define

\[
B_{i,t}=\{x|_{I_i(t)}:x\in\operatorname{supp}X,\ \tau_i(x)=t\}.
\tag{7}
\]

For absent t, this is the singleton empty projection. Fix one source word \(x_*\) and the realized tuple \(t_i=\tau_i(x_*)\). Choose independently a projection \(v_i\in B_{i,t_i}\) for each i. For each active i select a representative source word \(x_i\) whose transcript is t_i and whose projection is v_i. The choices of representatives may differ even between chunks of the same region. Assemble a single word y by putting v_i on \(I_i(t_i)\); this is well-defined and unique because the sets partition the coordinates.

**Claim.** The machine has an accepting path on y obtained by replaying each interval from the chosen representative for that interval's chunk, in the global order fixed by \(x_*\).

**Proof by induction over the global intervals, with a step-by-step inner induction.** Maintain the following invariant at the start of an interval.

- The global control state and both head positions equal those recorded in the tuple (hence those of the interval's representative).
- The actual tape content in the interval's own region equals that representative's content at this local instant. For the first-ever visit to a region, it is blank in both runs because no step outside that region can write there. For a subsequent visit in the same chunk, the same representative is used and the region was not modified while the work head was elsewhere. At a first visit of a later chunk, the previous chunk's end snapshot and the new chunk's start snapshot both equal the fixed tuple's corresponding snapshot; they coincide since intervening steps cannot write in the region. Thus the invariant follows from the last local interval irrespective of global gaps. A step writes only the old head's cell, including the step that exits a region.
- Every input symbol needed inside the interval equals the representative's symbol. To make this point explicit, let p and p' be the input-head positions at its start and end. By monotonicity, every input position read inside that interval lies in \([p,p']\). If \(p\le j<p'\) and \(j<N\), it is consumed by that interval, hence its bit in y comes from this chunk's chosen projection and matches the representative. If \(j\ge N\), it is the fixed end marker. The remaining case is \(j=p'<N\), a position read but not consumed in the interval. Its symbol is recorded at the interval end. In the fixed global schedule the future interval that consumes j starts on j: from the current end until its consumption the head cannot leave j without consuming it. All intervening boundary symbols at j in the original tuple are identical. The consuming interval's start symbol therefore forces its selected representative's projection at j to equal the current interval's end symbol. Hence y also has the correct bit at j. This reasoning covers an interval consuming zero bits, including repeated observation of the same position across regions. It does not assume conditional independence of any input bits.

Given these invariants, replaying the representative's next instruction is legal: all symbols that it reads coincide, the state coincides, and the instruction writes and moves as specified. For the deterministic machine this is exactly its transition; for a nondeterministic machine it is one of its allowed transitions. The region tape stays synchronized inside the interval; its end interface matches the fixed tuple. Induction over intervals yields a legal execution from the original blank initialization to the recorded accepting halt. □

Consequently every choice of projections yields an accepted input. The product has **exactly** \(\prod_i|B_{i,t_i}|\) elements because the coordinate sets are disjoint, and the map from projection choices to assembled words is injective. In particular, for every source word,

\[
\sum_i\log_2|B_{i,\tau_i(x)}|\le\log_2|A|.\tag{8}
\]

Note that equality of a single local transcript is not enough to splice whole paths. We fix the entire realized tuple as a skeleton and match each chosen representative only to its designated local component. Never assert equality of their unrelated components.

### 2.5 Adaptive coordinate inequality (S4)

Let \(p_{i,t}=\Pr[\tau_i(X)=t]\). For a fixed t the set \(I_i(t)\) is fixed, rather than random, and has size at most k. If \(p_{i,t}>0\), then

\[
\begin{aligned}
p_{i,t}&\le \Pr[X|_{I_i(t)}\in B_{i,t}]\\
&= |B_{i,t}|\,2^{-|I_i(t)|}.
\end{aligned}\tag{9}
\]

The second line is exactly the unconditional independence law (1), summing over distinct projections. There is no assertion that the source is independent conditional on t. Multiply the logarithmic inequality \(\log |B_{i,t}|\ge |I_i(t)|+\log p_{i,t}\) by \(p_{i,t}\) and sum only over positive probabilities. Writing \(H(\tau_i)=-\sum_t p_{i,t}\log p_{i,t}\), obtain

\[
\mathbb E\log |B_{i,\tau_i}|\ge\mathbb E|I_i(\tau_i)|-H(\tau_i).
\]

After summing over the fixed index universe, use the partition of all N coordinates and (8):

\[
\boxed{\log|A|\ge N-\sum_{i\in\mathcal I}H(\tau_i).}\tag{10}
\]

More strongly, some realized tuple has product logarithm at least the right-hand side, since the maximum of a finite collection is at least its weighted mean. Crucially the cost is the **sum of marginal entropies**, not the joint entropy. Replacing it by the joint entropy is not justified. For example, copying one uniform bit into J records costs J in the marginal sum and only one jointly.

### 2.6 Explicit coding bound (S5)

The following finite accounting is deliberately conservative and avoids an unstated variable-number-of-records encoding. For each active transcript with v intervals, encode v in w bits, the two snapshot flags in two bits, and each interval's two endpoints with 6w bits for times and positions, 2q bits for control states, and four bits for the two three-valued input symbols. Append b bits per flagged snapshot. The active code has length

\[
\ell(t)=w+2+v(6w+2q+4)+b f(t),\quad f(t)\in\{0,1,2\}.
\tag{11}
\]

This is injective and prefix-free: v and the flags are encoded first with fixed length, and then determine the total length. In particular, \(\sum_{t\text{ active}}2^{-\ell(t)}\le1\) (Kraft inequality, or directly count padded fixed-length extensions). This statement does not require any encoding of the actual input values beyond the explicitly listed interfaces.

To account for absence without charging one bit per potential index, let \(a=\lceil\log(2J)\rceil\) and \(\lambda=2^{-a}\le1/(2J)\). For each i use a reference subprobability q_i on transcript values: \(q_i(\mathrm{Absent})=1-\lambda\), and \(q_i(t)=\lambda 2^{-\ell(t)}\) for active values. Its total mass is ≤1. The cross-entropy inequality gives

\[
H(\tau_i)\le\mathbb E[-\log q_i(\tau_i)].\tag{12}
\]

One direct proof is Jensen for log: \(\sum_{p_t>0}p_t\log(q_t/p_t)\le\log(\sum_{p_t>0}q_t)\le0\). There is no problem from zero-probability types. This route may be easier to formalize than a separate Shannon coding theorem.

Since \(J\le(T+N+2)^2\), we have \(a\le2w+1\). Over all indices, the total cost of absent records is bounded by

\[
J[-\log(1-\lambda)]\le J\,2\lambda/\ln2\le1/\ln2<2.
\]

Here \(-\ln(1-u)\le2u\) for \(0\le u\le1/2\). The number of active records is ≤V, their total v is V, and their total snapshot flags equal \(2J_{\rm cut}\): one end and one start for each internal boundary. Summing (11)–(12) and taking expectation yields

\[
\begin{aligned}
\sum_i H(\tau_i)
&\le 2+(a+w+2)\mathbb E[\#\text{active}] +(6w+2q+4)\mathbb EV+2b\mathbb EJ_{\rm cut}\\
&\le 2+(9w+2q+7)(1+T/b+N/k)+2bN/k.
\end{aligned}\tag{13}
\]

This proves (2) by (10). If using a nonbinary fixed work alphabet directly, replace b bits per snapshot by b times a fixed symbol-width; all asymptotics persist. The generic bound assumes no randomized error. Its proof applies to deterministic and chosen nondeterministic accepting paths; the only acceptance property used is the existence of a legal accepting path.

### 2.7 Asymptotic extraction (S6)

Assume along growing input lengths that \(\log |A|=o(N)\), \(k/\log N\to\infty\), and \(k\le N\). If \(T_0\ge N^2\), the desired lower bound is immediate. Otherwise \(T=T_0+N+1\le O(N^2)\), so w = O(log N) with absolute constants; q is fixed. Choose \(b=\lfloor k/32\rfloor\) (eventually positive, with b ≥ k/64). The snapshot term is at most N/16. The contribution of (1+N/k) times O(log N) is o(N), as is the additive constant. Equation (2) forces

\[
(T/b)\log N=\Omega_M(N),\quad T=\Omega_M(Nk/\log N).
\]

Subtracting the O(N) drain cost does not change the order because k/log N diverges. Thus

\[
\boxed{T_0=\Omega_M(Nk/\log N).}\tag{14}
\]

This is a YES-input lower bound for exact acceptance sets with logarithmic size o(N). An acceptance density o(1) alone does not imply this condition, since \(\log|A|\) can still equal \(N-o(N)\). In particular, no universal PRG/HSG property is derived from (14).

## 3. Exactly independent small-circuit source

### 3.1 Finite field source (C1)

Let F = GF(2^n) with a fixed polynomial basis over GF(2), and identify the n-bit address x with its field element via that basis. Let \(1\le k\le2^n\) and choose \(a_0,\ldots,a_{k-1}\) independently uniformly in F. Fix any nonzero binary linear map \(\ell:F\to\mathbb F_2\). Define

\[
f_a(x)=\ell\left(\sum_{j=0}^{k-1}a_j x^j\right).
\tag{15}
\]

On any r ≤ k distinct field elements \(x_1,\ldots,x_r\), the evaluation map \(F^k\to F^r\) is a surjective linear map: its first r columns form a Vandermonde matrix with nonzero determinant \(\prod_{i<j}(x_j-x_i)\). Equivalently, interpolate a polynomial of degree less than r with any prescribed values. All fibers have size \(|F|^{k-r}\), so the output field elements are exactly independent uniform. A nonzero binary linear functional has two equally large fibers; hence the output bits are exactly r-wise uniform. This proves (1). The seed has kn bits, but the output distribution is not necessarily uniform on its distinct truth tables, which does not matter for Theorem 2.1.

### 3.2 Elementary circuit construction (C2, first end-to-end target)

Use a monic irreducible binary polynomial of degree n. To multiply two field elements, first compute the 2n−1 convolution coefficients with O(n²) AND/XOR gates. Reduce modulo the fixed irreducible polynomial using descending elimination or a fixed binary linear map with O(n²) XOR gates. Addition is O(n). Horner evaluation of (15) thus costs at most C0 k n² gates for an absolute constant, including hardwired constants and the final functional. This is a fixed-seed circuit; we do not need a uniform procedure to find the field basis or a small uniform circuit to compute all seeds simultaneously.

Count all topologically ordered circuits of at most S gates. Allow two extra constant wires (this overcounts the constant-free basis). For each gate choose one of 3 operations and at most 2 wires from n+S+2, and choose the output wire. An explicit overcount is

\[
|Y_{n,S}|\le (S+1)(n+S+2)\,[3(n+S+2)^2]^S.\tag{16}
\]

So \(\log|Y_{n,S}|=O(S\log(n+S+2)+\log(S+1))\). When S/n³ tends to infinity and S log(n+S+2)=o(N), take k = floor(S/(C0 n²)), reducing the constant as needed. The entire source is in the exact YES set; (14) and (16) imply

\[
\boxed{T_{\mathrm{MCSP}[S]}(N)=\Omega_M(NS/n^3).}\tag{17}
\]

This is the original D2699 result. The proof requires no bilinear-rank theorem, no zero-tail source and no DualFarBound. It is the recommended first unconditional end-to-end Lean milestone.

### 3.3 Binary matrix grouping lemma (C3)

Given a fixed q-by-m binary matrix M and m Boolean inputs, partition the inputs into groups of length L = max(1,floor(log m)). Within each group precompute every subset XOR using the recursion that extends the list of XORs by adding the next variable to each existing element. A group of g ≤ L costs at most 2^g gates (plus a shared zero). For each of the q output rows, choose the precomputed XOR corresponding to the row's subset in each group, and XOR those selected values. Fan-out is unbounded and wire selection by a fixed matrix is free, not a runtime lookup. The total is

\[
O\left(\left\lceil\frac mL\right\rceil(2^L+q)\right).
\tag{18}
\]

If m = ceil(sqrt k), q = ceil(k/m), then m and q are Θ(sqrt k), and for all k≥2 this is O(k/log(2+k)). The finite cases k=1,2 can be handled directly. Verify circuit well-formedness, shared nodes (do not expand a DAG to a formula), and gate count in Lean.

### 3.4 Intermediate D2700 packing (before the bilinear refinement)

Write m = ceil(sqrt k), q = ceil(k/m), pad coefficients with zero, and compute powers \(u_i=x^i\) and \(v_j=(x^m)^j\). Compute all \(A_j=\sum_{i<m}a_{jm+i}u_i\) using one fixed binary linear map with mn input bits and qn output bits. Applying the grouped matrix construction with group size Θ(log(mn)) costs O(kn²/log(2+kn)) gates; powers and Horner in x^m cost O(n² sqrt k). Thus

\[
CC(f_a)=O\left(n^2\sqrt k+\frac{kn^2}{\log(2+kn)}\right).
\tag{19}
\]

For S=N^μ this permits k=Θ_μ(S/n), yielding the D2700 lower bound Ω_{M,μ}(NS/n²). This is optional if C4 is implemented directly, but it is a useful intermediate proof/check of matrix synthesis.

## 4. Main circuit construction: bilinear packing (D2702)

### 4.1 External theorem and exact dependency

Let R_n be the bilinear rank of multiplication F×F→F over GF(2). A decomposition of length R has the form

\[
uv=\sum_{\lambda=1}^R A_\lambda(u)B_\lambda(v)c_\lambda,
\tag{20}
\]

where A_λ and B_λ are binary linear maps F→GF(2), and c_λ∈F. Couveignes and Ezome [R4, Theorem 1, printed p. 8] state the classical theorem, attributed to Chudnovsky, Shparlinski–Tsfasman–Vladut and Ballet, that the symmetric bilinear rank of multiplication in finite extensions over a finite field is bounded by an absolute constant times the extension degree. Symmetric rank also bounds ordinary rank. Specialize q=2: there exists an absolute Q with \(R_n\le Qn\) for all n≥1.

This input concerns the number of bilinear products only. It does **not** give linear total Boolean gate complexity for field multiplication. All evaluations of linear forms and other operations must be counted. The decomposition need not be efficiently found because fixed-seed circuit existence is nonuniform. For a full formal proof of the strongest result, this theorem itself must eventually be kernel checked, not installed as an `axiom`. See §9 for a less demanding elementary path.

### Theorem 4.1 (tensor-contracted polynomial evaluation)

For every n≥1, 1≤k≤2^n, fixed coefficient vector a, and field multiplication decomposition of length R, the function (15) has a circuit of size at most

\[
C\left[n^2\lceil\sqrt k\rceil+Rn\lceil\sqrt k\rceil+\frac{Rk}{\log(2+k)}\right]\tag{21}
\]

for one absolute constant C. In particular under the published linear rank theorem,

\[
\boxed{CC(f_a)=O(n^2\sqrt k+nk/\log(2+k)).}\tag{22}
\]

**Proof.** Set m=ceil(sqrt k), q=ceil(k/m), zero-pad the coefficient vector to mq. Let u_i=x^i for 0≤i<m and v_j=(x^m)^j for 0≤j<q. Compute all these powers, including x^m, by repeated multiplication in O((m+q)n²) gates using the elementary multiplier of §3.2. Distribute the polynomial and then substitute (20):

\[
\begin{aligned}
f_a(x)&=\ell\Big(\sum_{j<q}\sum_{i<m}a_{jm+i}u_iv_j\Big)\\
&=\bigoplus_{\lambda=1}^{R}\bigoplus_{j<q}
 B_\lambda(v_j)\,\Big(\bigoplus_{i<m}M^{(\lambda)}_{ji}A_\lambda(u_i)\Big),\\
M^{(\lambda)}_{ji}&=\ell(a_{jm+i}c_\lambda)\in\{0,1\}.
\end{aligned}\tag{23}
\]

Every matrix M^{(λ)} is constant after fixing a. The entries determine wires, not additional inputs. We have used F2-linearity of ℓ and the fact that the bilinear products A_λ(u_i)B_λ(v_j) are scalars in F2, so they pass through ℓ. Each linear form on n bits costs O(n) XORs. All A and B evaluations thus cost O(Rn(m+q)). Apply (18) to each of R matrices, for O(Rk/log(2+k)) gates. Multiply by B_λ(v_j) using one AND per pair (λ,j), and XOR all contributions using O(Rq) gates. This is absorbed by the preceding terms. All three main costs are explicit, with a constant-cost basis conversion to AND/OR/NOT. This proves (21), and (22) follows by R≤Qn. □

This is a statement about all fixed-seed circuits, not a joint-coordinate circuit with coefficients as inputs. Do not implement the coefficient-dependent matrix entries as runtime gates in the formal size estimate. Conversely, no free lookup or computation is allowed for entries depending on x.

### 4.2 Elementary alternative rank bounds (fallback)

D2702 gives a self-contained fixed-arity Toom–Cook argument: for any ε>0 choose a constant a≥2 with log_a(2a−1)<1+ε and a fixed extension of GF(2) containing ≥2a−1 points. Split each polynomial into a blocks, evaluate at those points, recursively multiply and interpolate. With zero-padding to powers of a, the number of leaf scalar products is (2a−1)^ceil(log_a n); each scalar product in the constant extension has O(1) binary bilinear rank. Every map before/after leaf products, including reduction modulo the fixed irreducible polynomial, is linear. This proves R=O_ε(n^{1+ε}) and with (21) yields Ω_{M,μ,ε}(NS/n^{1+ε}) for S=N^μ.

**Additional elementary option, derived in this handoff:** avoid recursive Toom–Cook. Choose t=ceil(log(2n)), E=GF(2^t), and 2n−1 distinct points in E. View two degree-<n binary polynomials as polynomials over E. Evaluation and interpolation are linear over GF(2); the 2n−1 pointwise E-products each have bilinear rank at most t² by schoolbook coefficient multiplication. Interpolate their polynomial product (degree≤2n−2); its coefficients belong to GF(2), so project to the binary coefficient vector and reduce modulo the fixed degree-n irreducible polynomial. Consequently

\[
R_n\le(2n-1)t^2=O(n(\log(2+n))^2).\tag{24}
\]

Substituting into (21) gives, for fixed 0<μ<1, k=Θ_μ(S/(log n)^2) and a fully elementary target Ω_{M,μ}(NS/[n(log n)^2]). For S=n^7 one can take k=Θ(S/(n log n)), yielding Ω_M(Nn^5/log n). These are handoff-derived fallbacks, not claimed historical D2702 results, and are not yet formalized. They may be easier to kernel verify than the deep linear-rank theorem. The polynomial-basis field used for the source is distinct from E; only the interpolation of ordinary polynomial multiplication needs E, so no subfield embedding of F into E is required.

## 5. Main consequences and sharpness of the source parameter

### Theorem 5.1 (D2702 candidate main result)

For a fixed 0<μ<1 and S=⌊2^{μn}⌋, let k=⌊c_μ S⌋ for a sufficiently small positive constant c_μ. Then k≤N and log k=Θ_μ(n). The first term of (22) is o(S); the second term is O_μ(c_μ S). Choose c_μ to absorb the absolute circuit constant, and take n large. Every source output lies in Y. From (16), log|Y|=O_μ(Sn)=o(N). Since k/n diverges, (14) gives

\[
T_{\mathrm{MCSP}[S]}(N)=\Omega_{M,\mu}(NS/n).
\tag{25}
\]

For S=n^7, set k=⌊c S log n/n⌋. Then log k=Θ(log n), and n² sqrt k=O(n^5 sqrt(log n))=o(S); the second term in (22) is O(c S). With a sufficiently small fixed c all seeds again are YES. Equation (14) now gives

\[
T_{\mathrm{MCSP}[n^7]}(N)=\Omega_M(Nn^5\log n).
\tag{26}
\]

For precise quantification, for every fixed exact decider M satisfying the model, there exist c>0 and n0 (depending on M and μ as appropriate) such that for every n≥n0 there is a YES input x on which the time is at least c times the displayed expression. For nondeterministic M this is a lower bound on its shortest accepting time for that x, hence also on the worst-case time of the machine if defined over all branches. If a finite-branching randomized algorithm has no false acceptances and has a positive probability of accepting every YES within a bounded time, choosing one such path gives the same result; do not generalize this to two-sided error or mere high-probability soundness.

### 5.2 Rao-type limit (D2700, D2702)

For a k-wise uniform distribution X, put h=⌊k/2⌋. For each I⊆[N] with |I|≤h consider the real function χ_I(x)=(-1)^{sum_{j∈I} x_j} on the support. In L²(X) these functions are orthonormal because χ_I χ_J=χ_{I△J}, and the expectation is zero for any nonempty symmetric difference of size≤k. Hence

\[
|\operatorname{supp}X|\ge\sum_{j=0}^{h}\binom Nj.\tag{27}
\]

For k≥2, the binomial term at h is ≥(N/h)^h, giving k log(N/k)=O(log|supp X|) (the k near N case can also be bounded by the simpler projection inequality k≤log|supp X|). Within Y, first use k≤log|Y|=O(S log(n+S+2)), then (27) to obtain

\[
k=O_\mu(S)\quad(S=N^\mu),\qquad k=O(S\log n/n)\quad(S=n^7).
\tag{28}
\]

Both match the chosen k to constants. This is an optimal-order statement only about the maximum exact independence possible within the YES set, not optimality of every source or of the overall time lower bound. The elementary dimension argument is classical (Rao-type); do not claim it as original. The novelty candidate is attaining the order with this size-efficient fixed-seed construction and applying it to the splicing theorem.

### 6.1 Fast recurrence-language barrier (D2700)

Fix rational 0<μ<1/2, k=2^{⌊μ n⌋}, m=n+1, F=GF(2^m) and a primitive α∈F. For t=0,…,N−1 set

\[
z_t=\ell\Big(\sum_{i=0}^{k-1}a_i\alpha^{it}\Big)
\tag{29}
\]

with independent uniform a_i and nonzero linear ℓ. The points α^t are distinct because the multiplicative group has order 2^{n+1}−1≥N; the source is exactly k-wise uniform by §3.1. Define D=mk and

\[
C(Z)=\prod_{i<k}\prod_{j=0}^{m-1}(Z+\alpha^{i2^j})=\sum_{j=0}^{D}c_jZ^j.
\tag{30}
\]

Frobenius squares and permutes the multiset of roots, hence c_j∈GF(2), c_D=1 and c_0=1 (all roots nonzero). For each α^i, C(α^i)=0, so for the binary sequence (29),

\[
\sum_{j=0}^{D}c_jz_{t+j}=0
\tag{31}
\]

on every valid window. Let A_rec be all words satisfying these equalities. The first min(D,N) bits may be chosen freely and uniquely determine the rest, so |A_rec|=2^{min(D,N)}. This is an extremely sparse language containing the source.

Each (29) has fixed-seed circuit O(n³+kn²): compute α^t by controlled multiplication using the n address bits of the integer t; use Horner as above. This is also a valid YES family at threshold S=N^μ after taking k=floor(S/(C n²)) instead of k≈S, without changing the exponent. Not all accepted words of the recurrence language are asserted to be YES.

**Uniform physical machine upper bound.** Copy the one-way input onto the physical work tape using a moving binary counter record and constant tracks, O(N poly(n)); read end marker, check length is a power of two, compute n. Construct a degree-m irreducible polynomial by enumeration with polynomial-time finite-field irreducibility tests (e.g. Frobenius/gcd criterion), factor 2^m−1 by trial division and test candidates for a primitive element using modular exponentiation. The combined search is O(N poly(n)) on a local polynomial-size work segment; no advice is used. Compute (30) by sequential multiplication by linear factors, maintaining an array of D+1 field coefficients; a crude O(D³ poly(n)) physical bound follows by charging O(D poly(n)) movement per field operation and O(D²) field operations. If D≥N the constraints are vacuous. Otherwise place the binary coefficient sequence c_0,…,c_{D−1} on a track over the first D bits of the copied input. For each recurrence window sweep its D cells to compute parity, compare to the next input bit, and slide the coefficient track one cell right by a carry sweep. The copied input track is stationary, and no random access is used. This costs O(ND poly(n)) including counters. Constant many finite tracks can be simulated in a fixed alphabet, and then by constant-size Boolean blocks. Thus

\[
T_{A_{rec}}=O(\operatorname{poly}(n)(N+D^3+ND))=O(Nk\operatorname{poly}(n)),\quad k\le N^{1/2}.
\tag{32}
\]

These are mathematical machine construction bounds; the full machine compiler is not yet in Lean. Verify the moving-counter and coefficient-track implementation explicitly before labeling (32) fully formal.

For μ<.01 this is o(N^1.01), although log|A_rec|=O(kn)=o(N), the source has exact k-wise independence and every source word has a small circuit. Hence a lower bound of fixed exponent 1+δ independent of μ cannot be obtained solely from these hypotheses for generic acceptance sets. In particular the desired universal marginal transcript cost ≤(1−δ)N is false if its other premises are just the ones in Theorem 2.1 and fast time. Equation (10) forces marginal cost ≥N−O(kn) in this example.

It is not a counterexample to a theorem that assumes exact MCSP correctness. For D<N the word 0^{N−1}1 is rejected by (31), but is the truth table of the AND of all n address bits, a size-(n−1) circuit.

**Sparse-edit variant.** The map z→(first D bits, all N−D recurrence residuals) is a bijection: given the prefix, residuals determine later bits recursively. A bit flip affects at most D+1 residuals. If ≤u flips are allowed, a language containing all edited sources is obtained by accepting residual weight ≤v=min(N−D,(D+1)u); its size is exactly \(2^D\sum_{j=0}^v\binom{N-D}{j}\). The sliding verifier counts residuals without increasing the exponent in (32). For u=O(k poly(n)), μ<1/2 the logarithmic size remains o(N). Its size is not guaranteed to be ≤|Y|. D2701 repairs that specific weakness.

### 6.2 Exact unknown-recurrence decoding with errors (D2701)

For d≥1, let C_d(L) be the binary length-L restrictions of doubly-infinite sequences satisfying some unknown reversible recurrence of degree d, with c_0=c_d=1. The coefficients and d consecutive initial bits determine the sequence in both directions, so |C_d(L)|≤2^{2d−1}. Distinct reversible degree-d sequences cannot agree on 2d consecutive positions: their difference is killed by the product of their two recurrence polynomials in the shift operator, of degree 2d with both extreme coefficients equal to one. A block of 2d zeros propagates both ways, forcing equality. Thus any extendible window of length 2d specifies at most one doubly-infinite sequence.

To decode a window w, solve the d equations in d−1 variables c_1,…,c_{d−1}:

\[
\sum_{j=1}^{d-1}c_jw_{t+j}=w_t+w_{t+d},\quad 0\le t<d.
\tag{33}
\]

If consistent, choose any solution, initialize with first d bits and extend both ways. It agrees with the window by induction on recurrence steps. Different solutions produce the same sequence by uniqueness above; the coefficient vector itself need not be unique. If inconsistent, treat the window as invalid.

Divide N into B equal consecutive blocks of length L. Define the exact language

\[
A_{err}=\{w:\exists z\in C_d(L)^B,\ d_H(w,z)\le u\}.
\tag{34}
\]

Assume L≥2d(2u+1). On each block, take its first 2u+1 disjoint windows of length 2d. If a valid center within global distance u exists, at most u windows in any block contain any error; thus more than half recover the same underlying sequence. Normalize each decoded candidate to its first 2d bits at the block start by reversible recurrence. Use a majority algorithm with invalid windows treated as a special symbol. If the candidate is invalid, reject; otherwise reconstruct the whole block, and sum actual Hamming discrepancies across all blocks. Accept iff total ≤u. If a valid center exists, majority finds its center in every block; if none exists the final direct distance check cannot falsely accept. This is exact decoding, not a heuristic and not a claim about distance beyond the guaranteed radius. Counting balls gives

\[
|A_{err}|\le 2^{(2d-1)B}\sum_{j=0}^u\binom Nj.
\tag{35}
\]

**Physical bound to verify separately:** each binary system can be solved in O(d^5 poly(n)) on one physical tape by naive sequential Gaussian elimination with charged shuttles. The windows occupy O(du) cells, and canonical normalization by backward steps costs O(u²d² poly(n)) over the windows, conservatively. Use a scratch track for the system near the start of each block, then a small moving state+coefficient record for streaming the block comparison, without moving the entire matrix for each bit. Move to the next block, erase/reuse scratch tracks, and keep the total error counter in the moving record. This yields

\[
T_{A_{err}}=O(\operatorname{poly}(n)[N(d+n)+B(d+u+n)^6]).
\tag{36}
\]

The formalizer must implement the scratch layout, majority comparison, canonical prefix normalization, moving record and initial length determination; this is not already a compiled-machine proof. For the parameter regime below, even the conservative polynomial preparation cost is negligible relative to N^{1+μ}.

Take fixed rational 0<μ<.01, S=2^{⌊μn⌋}, k=floor(S/(C n²)), u=floor(S/(C n)), d=(n+1)k and B=2^{floor(log n)}≤n, with a sufficiently large fixed C. For large n, L=N/B satisfies the window condition; (36) is N^{1+μ+o(1)}=o(N^1.01), since 6μ<1+μ. It contains (29), its sparse-error edits, piecewise recurrence sources, arbitrary permutations of the B high-address blocks, and reversal of individual blocks. The original source and its block permutations/reversals and sparse edits have small circuits: an address transformation on O(log n) high bits costs poly(n); an edit costs O(n) gates; choose C large enough. Full closure under arbitrary GL(n,2) is not asserted, and a finite counterexample to global recurrence-order invariance appears in the D2701 script.

By (35), log|A_err|≤(5/C+o(1))S. In contrast, every table with v=floor(S/(4n)) ones is computable with at most S gates for large n by an OR of v equality indicators and shared NOTs; hence

\[
\log|Y|\ge\log\binom Nv\ge v\log(N/v)\ge((1-\mu)/4-o(1))S.
\]

Taking C≥128 suffices eventually for |A_err|<|Y|. This defeats attempts to strengthen the generic theorem using just these particular closure properties and even the exact cardinality comparison with YES. It does not prove A_err⊆Y or A_err⊇Y. A_err misses a size-O(n) YES table: the indicator of the final u+1 positions. Any candidate center in the last block within u edits has at most u ones in the long preceding zero prefix; its length forces d consecutive zeros (otherwise length≤(u+1)d−1). Reversibility implies the center is identically zero, contradicting the final u+1 ones. Thus it is not an MCSP solver.

### 6.3 Why accepting-path-only arguments cannot suffice (D2701)

For a threshold S computable from n in poly(n) time with n≤S≤N (in particular rational exponential thresholds, using binary representations), an exact nondeterministic machine can copy the input, determine n, guess a legal topologically ordered circuit of at most S gates, and verify it on every address. The circuit description has O(S log(S+n)) bits. Store it and temporary gate values in a moving contiguous segment of length O((S+n)poly(n)) next to the copied table. For each address, evaluate gates in order, locating each source value by a physical sweep over that segment. Charge O((S+n)poly(n)) steps per gate, and slide the segment one position along the input copy after comparing its output. All branches, including invalid guesses, are time-bounded by

\[
O(N(S+n)^2\operatorname{poly}(n)).\tag{37}
\]

Circuit description validation can use the same sweeps and is absorbed by this bound. A YES word has an accepting branch, and NO words have none. For fixed 0<μ<.005 and S=2^{⌊μ n⌋}, (37) is o(N^1.01). This upper bound is specific to nondeterminism; it does not imply an efficient deterministic decider. It shows why even the *entire* YES family cannot give the desired fixed-exponent lower bound by reasoning that also applies unchanged to an arbitrary chosen accepting path of a nondeterministic machine. A new argument must exploit additional properties, such as deterministic rejection or constraints on deterministic computation. The machine implementation for (37) is another optional formal upper-bound target, not needed for (25).

### 6.4 Rejecting rectangles and their limitation (D2702)

Let Y⊆{0,1}^N be any nonempty set with |Y|≤2^h, integer h≥1. Take t=16h disjoint blocks of b≥2 coordinates, tb≤N, and the surjective linear syndrome map H:{0,1}^N→{0,1}^t given by the XOR of each block. Other coordinates are free. For σ in {0,1}^t let R_σ=H^{-1}(σ). This is a product of parity-constrained factors and free coordinates, of size 2^{N−t}. Uniform R_σ is exactly (b−1)-wise uniform: after fixing fewer than b coordinates each block still has a free bit to satisfy its parity, and the number of completions is independent of the prescribed pattern.

For any y, \(d_H(y,R_\sigma)=d_H(H(y),\sigma)\): a disagreeing parity requires at least one changed bit in that block and one flip suffices. Therefore the minimum distance to Y is the minimum syndrome distance to H(Y). With a uniform random syndrome, Hoeffding's inequality and a union bound give

\[
\Pr_\sigma[d_H(R_\sigma,Y)\le4h]
\le |Y|e^{-t/8}\le 2^he^{-2h}\le 2^{-h}.\tag{38}
\]

(The last inequality uses 2≥2 ln 2.) Thus most such rectangles are entirely NO and even at distance >4h from Y, despite entropy N−16h and only one constraint per active block. For Y=Y_{n,S} with S=N^μ, μ<1/2, one can take h=ceil of the circuit-count bound and b=S eventually, since tb=O(S²n)=o(N). Any small subset of parity constraints can nevertheless be satisfied by modifying a size≤S/2 circuit at one position in each disagreeing block, with O(n) gates per modification. High entropy, large local independence and small-subset satisfiability alone do not force a YES point in a rectangle.

For a second consequence, let X be any distribution supported on Y. Choose K uniformly in ker H independently of X; put Z=X+K. Then H(Z)=H(X) exactly. Conditional on X, Z is uniform in one affine fiber, so Pr[Z∈Y]≤2^{h+t−N}. If this upper bound is <1, conditioning Z on the NO event gives

\[
d_{TV}(H(Z\mid Z\notin Y),H(X))\le2^{h+t-N}.\tag{39}
\]

This uses the exact bound dTV(Z,Z|E)=Pr(E^c) and monotonicity under pushforward. It constructs a matched-syndrome hard comparison for these fixed linear features, not a universal indistinguishability result for arbitrary machines.

There is no proof that the rectangles in (38) are realized by local transcripts of a fast correct MCSP decider. This distinction is essential for the next research problem. For a deterministic exact decider, a splice product formed from a fixed rejecting tuple and legal local representative histories must be disjoint from Y: otherwise the same input has a legal rejecting execution and should accept. This is not true for nondeterministic acceptance. Finding a realized rejecting tuple that contradicts that constraint is a future research objective, not part of the present theorem.


## Source key for the archived notes

- R1. [Earlier machine convention](https://github.com/khanukov/p-np2/blob/4c8e15f5818649cd5054979dccc6763fdb6a2ca8/pnp4/Pnp4/Frontier/OneTapeMagnification/OneTapeMachine.lean). This repository defines its machine independently.
- R2. [CHMY, full version](https://eccc.weizmann.ac.il/report/2020/103/revision/1/download/).
- R3. [McKay, Murray and Williams, STOC 2019](https://doi.org/10.1145/3313276.3316396).
- R4. [Couveignes and Ezome, Theorem 1](https://arxiv.org/abs/2110.13763).
- R5. [Quantavane announcement](https://quantavane.com/results/new/one-tape-mcsp-lower-bound/).
