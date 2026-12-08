# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hooshmand’s Question 2.15 on right subindices under universal RSFA maximality

## Original statement

    Let $G$ be a group, let $A\subseteq G$, and put $D=A^{-1}A$. A right subfactor for $A$ is an inclusion-maximal set $B\subseteq G$ for which every element of $AB$ has a unique representation $ab$ with $a\in A$ and $b\in B$. Write $\mathrm{SubF}_r(G:A)$ for the family of such sets. The lower and upper right subindices are
    $$
    \lvert G:A\rvert^-=\inf_{B\in\mathrm{SubF}_r(G:A)}\lvert B\rvert,\qquad
    \lvert G:A\rvert^+=\sup_{B\in\mathrm{SubF}_r(G:A)}\lvert B\rvert.
    $$
    
    The right subfactor algorithm (RSFA) chooses $g_0\in G$ arbitrarily. After choosing $g_0,\ldots,g_n$, stop if $\bigcup_{i=0}^{n}Dg_i=G$. Otherwise choose $g_{n+1}$ outside this union. A run is maximal if the union of $Dg_i$ over all its terms is $G$.
    
    If every RSFA run for $A$ is infinite and maximal, what are the lower and upper right subindices? The Lean target expresses the answer $\lvert G:A\rvert^-=\lvert G:A\rvert^+=\aleph_0$ as a conditional statement.

## Source or original work

    Mohammad Hadi Hooshmand, Subindices and subfactors of infinite groups and numbers, arXiv:2604.08724v1 (9 April 2026), DOI 10.48550/arXiv.2604.08724.

## Definitions and assumptions

    The group $G$ is arbitrary and $A\subseteq G$. No run $g_0,\ldots,g_N$ ends at a first covering index $N\ge 0$, and every infinite run $(g_n)_{n\ge 0}$ has $\bigcup_{n\ge 0}Dg_n=G$.
