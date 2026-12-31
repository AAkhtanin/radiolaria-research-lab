# What changes when the answer may be chosen?

[Radik D1](https://github.com/AAkhtanin/radiolaria-radik/blob/82158b1ccd41e8cf5a15005520dfef6ad29bbd72/docs/green-m3-preview1/EVIDENCE.md#L1127-L1145) · [Code](choices.py) · [Transcript](choices-results.txt)

Every admissible row r has a nonempty set F(r) of acceptable answers. A view groups rows agreeing on the fields it reveals. Under ONE the response rule must name one answer valid in every row of the group. Under ALL it must give the exact answer set. The rule may depend on the view. A least view is contained in every sufficient view.

For two possible answers A,B there are four statuses per vertex of the three-bit cube. A vertex is absent, or it permits A, B or both. We checked all 4⁸−1 = 65,535 nonempty labelled tables.

| For every labelling of a fixed domain, the following has a least view | Domains out of 255 |
|---|---:|
| Report the whole answer set, ALL | 131 |
| Choose one acceptable answer, ONE | 20 |

ONE is easier to satisfy with a **given** view. That makes more views sufficient, and may leave the family without a least member. A least set for a specific labelling and a guarantee across all labellings are different questions.

## One example in each direction

On the full cube, only 000 forces A and only 011 forces B. Every other row allows both. Looking at y alone works. So does z alone. Each rule chooses A at 0 and B at 1. Their empty intersection cannot always choose correctly. ALL has a least view, the entire xyz. Contrast a domain containing only 000 with {A} and 011 with {A,B}. Now ONE needs nothing, while ALL can use y or z and has no least view.

In the [printing comparison](https://github.com/AAkhtanin/radiolaria-radik/blob/82158b1ccd41e8cf5a15005520dfef6ad29bbd72/docs/public/green-m3.0/research/tables/questions.tsv#L1-L3), at 146,600 cents one completion admits A and B and another only B. Choosing B is already justified. Listing all winners requires another fact. P01 (ALL) records three model calls. P02 (ONE) was a local comparison.

## Criteria

For ALL, the output F is an ordinary function into a set of possible answers. The Boolean connectivity argument applies verbatim. For necessity one may use two distinct singleton answer sets.

For ONE, fix I,J and K = I ∩ J. For **every** assignment of nonempty acceptable sets from an alphabet with at least two answers, sufficiency of I and J implies sufficiency of K exactly when, on each K-cell, all I values are equal or all J values are equal. The choice can vary by cell.

Sufficiency follows because that view already decides the whole cell. Conversely, if neither projection is constant, pick two rows differing on I. If they agree on J, choose a third row differing on J and pair it with the one whose I value differs from its own. There are now two rows different on both views. Force A and B respectively there, and allow both everywhere else. Both original views suffice while K fails.

Consequently every ONE labelling admits a least view exactly when no two rows differ in more than one coordinate. Indeed, if two differ on two coordinates the two singleton views give the preceding obstruction. Otherwise all rows lie on a single coordinate line. A common answer makes the empty view sufficient. If there is none, every sufficient view must contain the varying coordinate and that coordinate suffices. On the binary cube this leaves eight points and twelve edges.

## Why the published number is 4,928

For the particular views xy and xz, fix x and lay out the yz square. In 2·3⁴−2⁴ = 146 labellings the layer admits a common answer, counting an empty layer. If rows and columns separately admit an answer but the layer does not, forced A and forced B must be opposite corners. Four placements of A, one opposite B and two choices (absent or both) on each remaining corner give 16 more. The two x layers are independent. The failure count is 162²−146² = **4,928**, matching D1.

For ALL, 1+3·15 = 46 labellings are constant on the occupied part of the layer, including an empty layer. Two occupied opposite corners with distinct labels give 2·3·2 = 12 more. This yields 58²−46² = **1,248**. The empty table cancels in both differences. [The direct check](choices.py) verifies the two criteria on 7,140 domain/view pairs per contract and calculates the counts independently.
