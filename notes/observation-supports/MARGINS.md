# A unique table can carry a path with no least support

[Overview](README.md) · [Natural counts in Lean 4](Margins.lean) · [Finite checks](bridge.py) · [Four exceptions](LEAST.md)

Two different uses of “support” matter here. The **occupied set** D of a table consists of its positive cells. A **path support** is a subset of coordinates satisfying the two equations from [ULAM.AI, Definition 3.2](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=8), here evaluated on D. Weights determine D. We do not use them again in the path test.

## 1. From the three lines to three local reports

[Proposition 2.9, p. 6](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=6) gives a joint law for a pair of filtrations under its assumptions. In [Example 6.5, p. 18](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=18), each of three bits is fair and every pair disagrees almost surely. No triple of ordinary random variables can realize those three pair laws.

Replace the middle bit B by 1−B. The allowed pairs now say A = B, B = C and A ≠ C in the new labels. These are exactly the three relations in [Radik M2.JOIN](https://github.com/AAkhtanin/radiolaria-radik/blob/82158b1ccd41e8cf5a15005520dfef6ad29bbd72/docs/public/green-m3.0/research/exercises/run.py#L76-L92). Its set test uses only the allowed pairs. Giving each surviving pair probability 1/2 recovers the recoded pair laws. This correspondence was identified in comparing the examples. The runtime makes no claim to implement the underlying filtration lattice.

Take any three nonempty binary relations on AB, BC and AC. The 15³ = 3,375 labelled choices include 405 whose single-coordinate projections agree. To count the 405, classify by how many coordinates take both values. A relation covering both values on both sides has 7 possibilities. Otherwise it is forced once its two single-coordinate supports are given. Thus 8 + 12 + 42 + 343 = 405.

| Among these 405 | Count |
|---|---:|
| No compatible triple | 4 |
| Some triple, but no set of triples projects back to all three reports exactly | 236 |
| Exactly one set has the three given projections | 120 |
| Several sets do | 45 |

The four empty joins are the inconsistent parity triangles. Each edge requires agreement or disagreement, with an odd number of disagreements. Their count exhausts the four empty joins in the enumeration. If all three relations contain all four pairs, 35 different sets of triples have exactly those projections. Counts can distinguish situations that presence alone cannot.

## 2. Change the counts while every pair remains present

Keep the original three disagreements as preferred outcomes. Give each of AB, BC and AC the same 2 × 2 table in row and column order 0,1. Each has total 12 and each one-bit marginal is (6,6).

| Diagonal count s per cell | Off-diagonal count t per cell | Nonnegative **integer** joint tables |
|---:|---:|---:|
| 0 | 6 | 0 |
| 1 | 5 | 0 |
| 2 | 4 | 1 |
| 3 | 3 | 4 |

The top row is the three-lines pattern scaled to twelve observations. The next three rows are our variation. In all three, **every one of the twelve pair cells is positive**. The three totals each describe the same twelve prospective observations.

For s+t = 6, let u be the count of 001. Solving the margin equations in lexicographic order gives

    000   001   010   011   100   101   110   111
    s−u    u     u    t−u    u    t−u   t−u   s−t+u

The interval is max(0,t−s) ≤ u ≤ min(s,t). At s = 2 this forces u = 2, giving two copies of every nonconstant triple. At s = 3 there are four integer choices for u. With real weights the last interval gives a continuum. The [published M2.BAG routine](https://github.com/AAkhtanin/radiolaria-radik/blob/82158b1ccd41e8cf5a15005520dfef6ad29bbd72/docs/green-m3-preview1/mac/source/inputs/math3-02/app/math3_join.py#L138-L194) caps its answer at two, meaning at least two. The exact four is a separate result of the formula and enumeration.

Repeat the s = 2 rule after recoding the bits. Give each preferred outcome count 4 and each other outcome count 2. A 1 in the first column means disagreement is preferred.

| Preferences AB, BC, AC | Two absent triples in the unique table |
|---|---|
| 111 | 000 and 111 |
| 100 | 001 and 110 |
| 001, the M2.JOIN labelling | 010 and 101 |
| 010 | 011 and 100 |

The original four impossible inputs are triples of pair relations. The four outputs here are sets of vertices. The change of counts gives an explicit correspondence between the two lists.

## 3. The correspondence is exact for arbitrary counts

**Proposition.** Take any nonnegative 2 × 2 × 2 table T with labelled axes. Its three two-way margins have twelve strictly positive entries and determine T uniquely among all nonnegative tables on the eight cells **if and only if** its occupied set is the cube minus exactly two opposite vertices. This holds over the nonnegative integers and, separately, the nonnegative reals. Competitors may put weight on cells originally empty. A feasible T is part of the hypothesis.

**Proof.** Each given pair cell is the sum over an edge of the cube. The difference of two solutions must sum to zero on every edge. The cube is connected and bipartite, so the difference is a constant on even vertices and its negative on odd vertices. Conversely every such move keeps every margin unchanged.

There is exactly one nonnegative solution precisely when both parity classes contain a zero. Otherwise subtract 1 from the positive class and add 1 to the other for integer counts. For real weights use the minimum of the positive class. A zero in each class prevents both directions.

All pair cells are positive precisely when no two zero vertices are adjacent. Two zeros of different parity are then at distance three. Any further zero would be adjacent to one of these two. Conversely two opposite zeros with the remaining six counts positive satisfy both conditions. This proves the proposition.

[Margins.lean](Margins.lean) proves the natural-count statement for arbitrary counts, with no upper bound. It numbers the four even vertices and places their antipodes at the corresponding odd indices. The coordinate lemma checks which pairs are cube edges. The twelve labelled edge sums are the margins. The real-valued statement and the link below are written arguments.

**Consequence.** The possible occupied sets in this proposition are exactly the four domains where every Boolean decision has a least determining coordinate set, yet some admissible path under the restricted equations has no least support. See [the cube proof](LEAST.md#2-the-four-exceptions-on-the-three-bit-cube). At total 12 there are 4 · C(11,5) = 1,848 such tables. The factor counts positive compositions on the six occupied cells.

## 4. Checks and limits

[Independent counts](bridge-results.txt) classify all 50,388 nonnegative integer tables of total 12, grouped by margins. [Radik replay](bridge-radik.txt) also compares the three-relation census, the symmetric slices and the four relabellings with the pinned set and bag routines. The full count census is independent of the application.

Run the standalone calculation with Python 3.11+ or add the local source path from the pinned repository. The second command checks the file digest before loading it. The module is a pure calculation. No running Radik service is required.

~~~sh
python3 -ISB bridge.py
python3 -ISB bridge.py /path/to/radiolaria-radik/docs/green-m3-preview1/mac/source/inputs/math3-02/app/math3_join.py
lean Margins.lean
~~~

## 5. Can the three reports themselves come from subspaces?

Yes for the three central rows of §2, even though the first has no ordinary coupling. Here is a direct construction in the **classical finite subspace model** of Example 6.5. Count dimensions before dividing by 12. In a coordinate block labelled by a bit triple, include that basis vector in exactly the subspaces whose bits are one. A plane with three distinct lines contributes (0,1,1,0) to each pair report. Contributions add under direct sums.

| Each pair | Twelve-dimensional construction |
|---|---|
| (1,5,5,1) | One coordinate for each nonconstant triple, plus three copies of the three-line plane |
| (2,4,4,2) | Two coordinates for each nonconstant triple |
| (3,3,3,3) | Three coordinates for each even-parity triple |

In the first row the six coordinates give (1,2,2,1) before the three planes are added. The second row even has [another realisation with a different triple intersection](THREE-LINES.md). This only uses the classical model. We make no claim of an arithmetic object, or of priority for the elementary alternating move.
