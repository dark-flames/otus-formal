{-# OPTIONS --without-K --safe #-}
module Otus.Syntax.Typed where

open import Otus.Syntax.Typed.Base public
open import Otus.Syntax.Typed.Properties public
open import Otus.Syntax.Typed.Telescope public
open import Otus.Syntax.Typed.Tuple public
open import Otus.Syntax.Typed.Reason public

-- Opt in to telescope notation. Pi, Lam and application are unary.
import Otus.Syntax.Typed.Function
module Curried = Otus.Syntax.Typed.Function
