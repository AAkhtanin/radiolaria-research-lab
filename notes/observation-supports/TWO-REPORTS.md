# Which two pair reports suffice to choose a question?

[Assumptions and normal forms](ASK.md) · [Worked example](ONE-QUESTION.md) · [Independent enumeration](select_pair.py) · [Output](select-pair-results.txt)

The reader knows the family of [64 labelled report triples](ONE-QUESTION.md#exactly-eight-rows-and-four-bit-changes-under-the-original-controls). The particular triple and the underlying eight records are hidden. All 160 completions are possible, including multisets with duplicates. On the distinct occupied rows, does every admissible path supported on both kx and ky also have support on k?

1. Before seeing any counts, fix two of the six pair histograms.
2. See only those two histograms and choose one full row kxyz. Ask whether it occurs at least once.
3. Decide the support question using only those same histograms and the yes or no answer.

**Exactly one of the 15 choices works across this family, xy and kz.** The reader needs neither a three-column histogram nor prior knowledge of whether duplicates are allowed. We count fixed choices of histograms here. The number of bits needed to encode them is a separate question.

## An explicit rule

In each of xy and kz, the counts are a permutation of 3,2,2,1. Let (x₀,y₀) be the xy cell of count three, x₁ the x coordinate of its count-one cell, and (k₊,z₀) the kz cell of count three. Set

    x = 1 − x₁
    query = (1 − k₊, x, y₀, z₀ XOR x XOR x₀).

**Yes means transfer fails.** For the original example xy = (3,2,1,2) and kz = (3,2,2,1) in binary order. The question is 1000.

To check the rule, use the four representatives in [ASK.md](ASK.md#why-it-works). The retained corner is 00 and its edit on key 0 changes z from 0 to 1. Write four consecutive counts in the order 00,01,10,11.

| Gained corner | Edited keys | kx | ky | xy | kz | xz | Query |
|---|---|---|---|---|---|---|---|
| 01 | same | 2231 | 2222 | 3212 | 2231 | 3221 | 0000 |
| 01 | different | 2132 | 1232 | 3212 | 2132 | 3221 | 0000 |
| 10 | same | 2222 | 2231 | 3122 | 2231 | 2231 | 0101 |
| 10 | different | 2222 | 2231 | 3122 | 3122 | 2231 | 1101 |

In each row the query occurs on the failing completion and on none of the passing ones. Complementing k, y or z changes only that bit of the chosen row. Complementing x flips both x and x₀, leaving the last bit unchanged. The rule therefore works on the four entire orbits.

## Why the choice of two reports matters

For each of the 64 report triples, list all 16 possible presence questions with both possible interpretations. Keep a question and interpretation precisely when they work for every multiset completing the triple. Group report triples by the two visible histograms. An immediate rule exists if and only if the retained sets have a common element in **every** group. A rule may choose a different question and interpretation in different groups. This exhaustive finite test covers arbitrary deterministic selectors. It gives 48 groups for xy with kz and no failure. Every other fixed pair has at least one failing group. See [all 15 results](select-pair-results.txt).

A short symmetry argument explains the calculation. The [robust questions](ASK.md) lie in the changing kx block at x=0 for the first two representatives above, and in both changing blocks for the last two. An invisible change that moves all usable queries to disjoint blocks prevents even selecting a question.

- If k or x is absent, complement that bit in the first representative.
- If one report is kx, use its uniform counts in the last two representatives. If the other report omits k, flip k in the third representative. Otherwise flip x in the fourth. The valid blocks are disjoint in either comparison.
- For ky with xy or xz, flip k in the first representative, where ky is uniform.
- This leaves kz with xy or xz. The latter omits y. Flipping y preserves the visible reports and reverses the interpretation of every usable row query in the first representative, because its changing block switches diagonals.

## Delay interpretation by one bit

With kz and xz a query can always be chosen. Let (k₊,z₀) be the kz cell of count three. Let x and u denote the x coordinates of the xz cells of counts three and one, respectively. Ask about

    (1 − k₊, x, 0, z₀ XOR [x = u]).

The four normal forms give the same four queries in the table. Independent complements of k,x,z relabel the corresponding bits. A complement of y switches the interpretation. **One extra bit after selection** therefore suffices, namely the y coordinate of the count-three xy cell. If it is zero, yes means failure. If it is one, no means failure. The paired instances related by a y flip show why that information is needed here. This is a different information budget from immediate interpretation.

## The promise matters

    0000 0001 0010 0101 0110 1000 1011 1110
    0000 0001 0010 0101 0110 1000 1010 1111

These tables agree on xy, kz and the presence of 1000. Both have connected layers and two shared contexts. Only the first fails transfer. The second is outside the family. The rule above is restricted to the stated family and two fixed reports. Adaptive report acquisition, arbitrary yes-or-no predicates and arbitrary eight-record inputs are outside the claim.
