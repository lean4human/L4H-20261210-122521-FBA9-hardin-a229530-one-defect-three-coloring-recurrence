# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hardin’s OEIS A229530 one-defect three-coloring recurrence conjecture

## Original statement

    Take an array with $n\ge 1$ rows and four columns. Join two cells by a bond when their columns are consecutive and their row indices differ by at most one. Let $a(n)$ count the colorings by $0,1,2$ with exactly one bond joining cells of the same color. Read the array row by row, from left to right in each row, and number the colors in order of first appearance, starting at $0$.
    
    Does the following recurrence hold for every integer $n\ge 6$?
    $$
    a(n)=14a(n-1)-57a(n-2)+56a(n-3)-16a(n-4)
    $$

## Source or original work

    R. H. Hardin, The On-Line Encyclopedia of Integer Sequences, A229530 (entry dated 25 September 2013). OEIS A229530, first FORMULA line (“Empirical: a(n) = … for n>5”). NAME defines the colorings and OFFSET is 1.

## Definitions and assumptions

    Rows are indexed by $0\le i<n$ and columns by $0\le j<4$. The undirected bonds join $(i,j)$ to $(i,j+1)$, $(i,j)$ to $(i+1,j+1)$, and $(i,j+1)$ to $(i+1,j)$ whenever both cells lie in the array. Each such bond is counted once. The array has open boundaries and no vertical bonds. Fewer than three colors may occur, in which case their first appearances use an initial segment of $0,1,2$. The recurrence is an equality over the integers.
