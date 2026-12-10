# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Recurrences for weighted binary products

## Original statement

    For any integers $\alpha,\beta,\gamma$, define $f_{\alpha,\beta,\gamma}(t)$ for integers $t\ge0$ by the coefficients of the formal power series
    $F(x)=\sum_{t\ge0}f_{\alpha,\beta,\gamma}(t)x^t=x\prod_{j\ge0}(1+\alpha x^{2^j}+\beta x^{2^{j+1}}+\gamma x^{2^{j+2}})$
    over $\mathbb Z$. Each coefficient depends on finitely many factors. Writing $f=f_{\alpha,\beta,\gamma}$, one has $f(0)=0$, $f(1)=1$ and, for every integer $r\ge1$, $f(2r)=\alpha f(r)$ and $f(2r+1)=f(r+1)+\beta f(r)+\gamma f(r-1)$.
    
    Moreover, the coefficient sequences $f_{1,1,1}$, $f_{1,1,-1}$, $f_{1,-1,-1}$ and $f_{-1,-1,-1}$ agree at all indices $t\ge0$ with A309019, A309020, A309021 and A309022, respectively. These OEIS sequences are independently specified by initial terms $a(0)=0,a(1)=1$ and the even and odd recurrences just displayed, using the respective triples of weights.

## Source or original work

    Mathesis: hardin-barker-a209723-edge-differences, version 6.
    Original manuscript: https://github.com/mathesis-papers/10.5281-zenodo.23903300-zeros-and-ones-of-a309019-a002487-proof-of-beck-s-conjectures/blob/7aad39518ae680597f526f25eaff33c2277672f1/versions/v6/manuscript/note.tex
    Statement location: quote_1: bytes 12236..12729 sha256 bc96c3b6a1ff8a258375cfd8a302185c4da4233d9bb52561798f60cc9fd7209d; quote_2: bytes 12744..13061 sha256 6d9368f03a749bcbce9315a475b5ab56c526d670864cb34557c1861fdcd0400e
    Mathesis target: mathesis-papers/10.5281-zenodo.23903300-zeros-and-ones-of-a309019-a002487-proof-of-beck-s-conjectures/direct-ca02da3a897d67a551c5c943
    Source SHA-256: b423f94b700c747016a2448cb0a847acad6619366e563ab4170567e2ab58a598
    Target SHA-256: 444cbf757653042a2262f860af412bc52509114de27c75aa44b93750ce4cb30e
    Public package SHA-256: b62d372cc28d54f268e91688410e7de920fd504d14dbac70f1ca904d4ee46009

## Definitions and assumptions

    definitions: For integer weights α,β,γ, f(t) is the degree-t coefficient of F(x)=x ∏_{j≥0}(1+αx^(2^j)+βx^(2^(j+1))+γx^(2^(j+2))) in ℤ[[x]]. Only finitely many factors affect each degree. The cited OEIS FORMULA entries also specify the four named sequences by recursion from a(0)=0 and a(1)=1. For each r≥1, their even terms a(2r) are a(r) in A309019–A309021 and −a(r) in A309022. Their odd terms a(2r+1) are a(r+1)+a(r)+a(r−1) in A309019, a(r+1)+a(r)−a(r−1) in A309020, and a(r+1)−a(r)−a(r−1) in A309021 and A309022.
    
    domains: Weights α,β,γ are arbitrary integers. t≥0 and r≥1 are integer indices. Coefficients and terms of the four zero-indexed sequences lie in ℤ.
    
    quantifiers: For every α,β,γ, the two initial coefficient equalities hold and for every integer r≥1 both recurrences hold. For each of the four stated sign triples the corresponding equality of sequences holds at every t≥0.
    
    assumptions: No sign or nonzero restriction on the weights. The coefficients are defined by the product.
    
    boundaries: Degree zero is zero, degree one is one, and r=1 includes f(0) on the right. The product allows zero and negative weights.
    
    nonvacuity: The paper identifies the four choices (1,1,1),(1,1,−1),(1,−1,−1),(−1,−1,−1). In particular the unsigned product gives f(0)=0 and f(1)=1. All integer triples are allowed.
    
    prerequisites: Separate the j=0 factor to obtain xF(x)=(1+αx+βx²+γx⁴)F(x²) and compare coefficients. The unsigned recurrence specializes the binary partition method of Anders et al. The cited OEIS recursions determine their four sequences uniquely because all right-hand indices are smaller than the index being evaluated.
