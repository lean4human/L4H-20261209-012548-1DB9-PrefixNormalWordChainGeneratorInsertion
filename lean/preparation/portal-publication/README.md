# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Valid Insertion Positions in Prefix Normal Word Chain Generators

## Original statement

    Let $c_t$ be the word after the first $t$ flips of a prefix normal word chain generator $\sigma$ of length $n\ge 1$. For every $0\le k\le n$, insert $n+1$ after the first $k$ entries of $\sigma$. Prove that the resulting permutation is a prefix normal word chain generator if and only if for every $0\le t\le k$ and every $0\le \ell<n$, the suffix of $c_t$ of length $\ell$ contains strictly fewer ones than the prefix of $c_t$ of length $\ell+1$. In particular, the valid slots are exactly those before the first time when such an inequality fails.

## Source or original work

    Duncan Adamson, Moritz Dudey, Pamela Fleischmann and Annika Huch, Word Chain Generators for Prefix Normal Words, arXiv:2508.19619v1 (27 August 2025). §3, p. 15, paragraph beginning “Going one step further”, including “In which cases will the new generator (not) be prefix normal?” See also Theorem 20 (p. 12), Remark 21 (p. 14), Proposition 24 (p. 15), and Proposition 25 and the insertion algorithm (p. 16).

## Definitions and assumptions

    The generator is a permutation of the coordinates 1 through n. It starts with the all-ones word and changes the named coordinate to 0 at each step. Every state is prefix normal if each contiguous factor has at most as many ones as the prefix of the same length. An empty suffix contains zero ones.
