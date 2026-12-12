{-# OPTIONS --without-K --safe #-}
module Otus.TwoLevel.Syntax.Typed.Cumulativity where

open import Otus.TwoLevel.Syntax.Untyped

private
  variable
    s : Sort
    A B C : Tm s
    u : Universe
    R S : Tm s → Tm s → Set

-- The type assigned by a typing derivation can change by conversion or cumulativity.
data Conversion {s : Sort} (R : Tm s → Tm s → Set) : Tm s → Tm s → Set where
  same : Conversion R A A
  equal : R A B → Conversion R A B
  raise : Conversion R (Univ u) (Univ (lsuc u))
  _then_ : Conversion R A B → Conversion R B C → Conversion R A C

infixr 4 _then_

mapConversion : (f : Tm s → Tm s)
  → (∀ {A B} → R A B → Conversion S (f A) (f B))
  → (∀ u → Conversion S (f (Univ u)) (f (Univ (lsuc u))))
  → Conversion R A B → Conversion S (f A) (f B)
mapConversion f eq up same = same
mapConversion f eq up (equal p) = eq p
mapConversion f eq up (raise {u = u}) = up u
mapConversion f eq up (p then q) = mapConversion f eq up p then mapConversion f eq up q

convert : {P : Tm s → Set}
  → (∀ {A B} → P A → R A B → P B)
  → (∀ {u} → P (Univ u) → P (Univ (lsuc u)))
  → Conversion R A B → P A → P B
convert conv cum same a = a
convert conv cum (equal p) a = conv a p
convert conv cum raise a = cum a
convert conv cum (p then q) a = convert conv cum q (convert conv cum p a)
