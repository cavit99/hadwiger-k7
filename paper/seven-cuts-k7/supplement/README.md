# Section 6 — verification supplement

From this directory, with Python 3 and python-sat installed (tested with CPython 3.14 and python-sat==1.9.dev25):

    python3 -B check.py > checked && cmp checked manifest

Do not disable assertions. No network, witness finder, prior census or SAT search is needed for replay. Each manifest row gives graph mask, last stage used, clause count and SHA-256 of ordered DIMACS clause lines (without header). Bits for edges ij, i<j, are numbered j(j−1)/2+i. Vertex subsets are seven-bit masks.

census.py fixes independent triples 012 and 345, enumerates the remaining 15 bits, screens and canonicalises over all permutations. masks is a comparison list, not an input. rules.py uses restricted-growth strings for partitions. Stages are cumulative:

* local: FamilySAT (disjointness, exact classes, five-block witness, spare rule); attachments/supports (two adjacent sets, one assignment per eligible root triple per side, deleting surplus edges, retaining minimal supports); unique_neighbour, two_pairs_no_rainbow (fixed-path exclusion and guarded trade), rev_enhanced (reversible split, separation, double consequence and stable-end alternatives).
* paired: paired_colours/options/contractions (one terminal forest choice per pairing, all switches and all proper quotients). A global exchange of the two colour names does not change a partition.
* ordered: add_patterns (pair rule), add_ordering (Setting 1). Both require specified adjacencies.
* joint: exclusions/replay. A .models row gives two (root triple, chosen subset) pairs followed by seven disjoint connected bags as bitsets on vertices 0–10. Hubs 7,8 and 9,10 represent the two sides. The checker reconstructs the edges, checks connectivity and adjacency and excludes the selector pair in both orders.

The 103 gzip files named by mask contain a stage line and reverse-unit-propagation additions, with deletions omitted. MiniSat22 checks the negation of each addition up to contradiction and then tests for contradiction with no assumptions. This checks the generated formulas, not the mathematical justification of their clauses. Expected counts: 85 local, 9 paired, 2 ordered, 7 joint.

Optional regeneration in a separate fresh copy: retain the source files (including structure.cpp) and an empty proofs/ directory. Build the optional witness finder with
    c++ -O2 -std=c++20 -shared -fPIC joint_models.cpp -o models.so
then run python3 -B check.py --generate > new-manifest. This uses CaDiCaL 1.9.5 via PySAT. Proof traces may differ.
