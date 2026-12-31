# Change one bit and reverse support intersection

Construct two sets of eight distinct rows (k,x,y). Use k and y in {0,1,2} and x in {0,1}. Make the second set by flipping x at exactly one row of the first. Keep row indices fixed. Both sets must satisfy all of the following.

1. All three keys occur. Within each key, the contexts (x,y) are connected by moves that keep either x or y fixed.
2. Each pair of distinct keys shares exactly one context. No context occurs at all three keys.

For a field set L, let E(L) mean equality on L, computed on the current eight rows. Write ∨ for the least equivalence containing the union. For an equivalence R on the row indices define

    N_L(R) = (R ∨ E(L)) ∩ E(all fields outside L).

Write I = {k,x}, J = {k,y}, K = {k}. The transfer property says that every equivalence R fixed by both N_I and N_J is also fixed by N_K.

- On the first set, exhibit a counterexample R. Supply its partition as eight nonnegative integer labels in 0..7. Equal labels mean equivalent indices. Also give two distinct indices that N_K relates but R does not.
- On the second set the transfer property must hold for every equivalence R. The grader checks this independently. You do not need to submit a proof.

Submit UTF-8 JSON in candidate.json, at most 4,096 bytes. The complete object must have the shape below, with the descriptive strings replaced by the specified values.

    {"answer": {
      "rows": "array of eight [k,x,y] integer triples for the first set",
      "flip": "integer row index from 0 through 7",
      "labels": "array of eight integer class labels",
      "extra": "array of two distinct integer indices from 0 through 7"
    }}

All indices are zero-based. Key order and the numbering of classes are immaterial. Use exact integers and no extra fields. Output only the JSON object.
