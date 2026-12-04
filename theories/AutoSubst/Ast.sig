sort : Type
grade : Type
term(tRel) : Type

tSort : sort -> term

tProd : grade -> term -> (bind term in term) -> term
tLambda : grade -> term -> (bind term in term) -> term
tApp : grade -> term -> term -> term

tNat : term
tZero : term
tSucc : term -> term
tNatElim : grade -> grade -> (bind term in term) -> term -> term -> term -> term

tEmpty : term
tEmptyElim : (bind term in term) -> term -> term

tSig : grade -> term -> (bind term in term) -> term
tPair : grade -> term -> (bind term in term) -> term -> term -> term
tFst : term -> term
tSnd : term -> term

tId : term -> term -> term -> term
tRefl : term -> term -> term
tIdElim : term -> term -> (bind term , term in term) -> term -> term -> term -> term