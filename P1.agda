flip : {A B C : Set} -> (A -> B -> C) -> B -> A -> C
flip f a b = f b a 

compose : {A B C : Set} -> (B -> C) -> (A -> B) -> A -> C
compose f g a = f (g a)

data Bool : Set where
    true : Bool
    false : Bool

recBool : {C : Set} -> C -> C -> Bool -> C
recBool cTrue cFalse false = cFalse
recBool cTrue cFalse true = cTrue

not : Bool -> Bool 
not bool = recBool false true bool 

data _×_ (A B : Set) : Set where
 _,_ : A -> B -> A × B 

recProduct : {A B C : Set} -> (A -> B -> C) -> A × B -> C 
recProduct f (a , b) = f a b

indProduct : {A B : Set} -> (C : A × B -> Set) -> ((a : A) -> (b : B) -> C (a , b)) -> ((x : A × B) -> C x)
indProduct C f (a , b) = f a b 

pi1 : {A B : Set} -> A × B -> A 
pi1 = recProduct (λ a b -> a) 

pi2 : {A B : Set} -> A × B -> B 
pi2 = recProduct (λ a b -> b)

lemaGeneracionParIda : {A B : Set} -> (C : A × B -> Set) -> ((x : A × B) -> C x) -> ((a : A) -> (b : B) -> C (a , b))
lemaGeneracionParIda C f a b = indProduct C (λ a b -> f (a , b)) (a , b)

lemaGeneracionParVuelta : {A B : Set} -> (C : A × B -> Set) -> ((a : A) -> (b : B) -> C (a , b)) -> (x : A × B) -> C x 
lemaGeneracionParVuelta = indProduct 

data ⊥ : Set where

⊥-elim : {C : Set} -> ⊥ -> C
⊥-elim () -- Basicamente si se tiene ⊥, se puede derivar cualquier tipo C

exFalsoQuodlibet : {A B : Set} -> (A -> ⊥) -> A -> B 
exFalsoQuodlibet f a = ⊥-elim (f a)

data ⊤ : Set where
 tt : ⊤

indUnit : {C : ⊤ -> Set} → C tt -> (x : ⊤) → C x
indUnit a tt = a

