{-# OPTIONS --without-K --safe #-}
module Otus.Semantics.Completeness.Rules.Adjunction where

open import Otus.Utils
open import Otus.Syntax.Untyped
open import Otus.Semantics.Normal
open import Otus.Semantics.Completeness.Relation
open import Otus.Semantics.Completeness.Validity
open import Otus.Semantics.Completeness.Relation.Evaluation

open Product
open Related
open Layer using (PERU; PERF; PERUnivPi)

private
  variable
    Γ : Context
    A B a b : Val
    X Y t t′ : Comp
    k k′ : Val
    u v : Universe
    j : ℕ
    ρ θ : Env

validU : Γ ⊨ X ≡ Y ∷ Uc u → Γ ⊨ U X ≡ U Y ∷ Uv u
validU {u = u} (_ , p) = lsuc u , λ e → let related l r h = asTypes (p e)
  in asTerms (related (ETmU l) (ETmU r) (PERU h))

validThunk : Γ ⊨ t ≡ t′ ∷ X → Γ ⊨ Thunk t ≡ Thunk t′ ∷ U X
validThunk (u , p) = u , λ e → let atType (related l r h) (related a b q) = p e
  in atType (related (ETmU l) (ETmU r) (PERU h)) (related (ETmThunk a) (ETmThunk b) (related EForce EForce q))

validForce : Γ ⊨ a ≡ b ∷ U X → Γ ⊨ Force a ≡ Force b ∷ X
validForce (u , p) = u , λ e → run (p e)
  where
    run : ρ ∣ θ ⊨[ u ] a ≡ b ∷ U X → ρ ∣ θ ⊨[ u ] Force a ≡ Force b ∷ X
    run (atType (related (ETmU l) (ETmU r) (PERU h)) (related a b (related f g q))) =
      atType (related l r h) (related (ETmForce a f) (ETmForce b g) q)

uEta : Γ ⊨ a ≡ a ∷ U X → Γ ⊨ a ≡ Thunk (Force a) ∷ U X
uEta (u , p) = u , λ e → run (p e)
  where
    run : ρ ∣ θ ⊨[ u ] a ≡ a ∷ U X → ρ ∣ θ ⊨[ u ] a ≡ Thunk (Force a) ∷ U X
    run (atType ty@(related (ETmU l) _ (PERU h)) (related a b (related f g q))) =
      atType ty (related a (ETmThunk (ETmForce b g)) (related f EForce q))

validFree : Γ ⊨ A ≡ B ∷ Uv u → Γ ⊨ Free j A ≡ Free j B ∷ Uc u
validFree {u = u} (_ , p) = lsuc u , λ e → let related l r h = asTypes (p e)
  in asTerms (related (ETmFree l) (ETmFree r) (PERF h))

validRet : Γ ⊨ a ≡ b ∷ A → Γ ⊨ Ret j a ≡ Ret j b ∷ Free j A
validRet (u , p) = u , λ e → let atType (related l r h) (related a b q) = p e
  in atType (related (ETmFree l) (ETmFree r) (PERF h)) (related (ETmRet a) (ETmRet b) (returns q))

-- Pick one level for both annotations. Under the fresh argument
-- the result X is weakened, hence the codomain PER is constant.
module Sequencing {j ρ θ A B X Y u}
  (D : ρ ∣ θ ⊨[ u ] A ≡ B) (R : ρ ∣ θ ⊨[ u ] X ≡ Y) where

  producer : ρ ∣ θ ⊨[ u ] Free j A ≡ Free j B
  producer = related (ETmFree (runₗ D)) (ETmFree (runᵣ D)) (PERF (result D))

  continuation : ρ ∣ θ ⊨[ u ] Cont A X ≡ Cont B Y
  continuation = related (ETmPi (runₗ D) _) (ETmPi (runᵣ D) _) (PERUnivPi (result D) λ arg →
    related (EClosure₁ (ETmU (ETmSubst (ESbDropₛ ESbId) (runₗ R))))
            (EClosure₁ (ETmU (ETmSubst (ESbDropₛ ESbId) (runᵣ R)))) (PERU (result R)))

  run : Related (⟦ t ⟧ ρ ⇝_) (⟦ t′ ⟧ θ ⇝_) (At.El u (result producer)) →
    Related (⟦ k ⟧ ρ ⇝_) (⟦ k′ ⟧ θ ⇝_) (At.El u (result continuation)) →
    Related (⟦ Bind j A X t k ⟧ ρ ⇝_) (⟦ Bind j B Y t′ k′ ⟧ θ ⇝_) (At.El u (result R))
  run (related l r (returns h)) (related f g act) = let
      related p q (related s s′ e) = act h
    in related (ETmBindRet l f p s) (ETmBindRet r g q s′) e
  run (related l r (blocked h)) (related f g act) = let
      frame = λ x → let
          a , la , ra = Readback.readType u (result D) x
          b , lb , rb = Readback.readType u (result R) x
          n , ln , rn = h x
          fresh = Readback.reflectNe u (result D) (varNe x)
          related p q e = act fresh
          body , lhs , rhs = Readback.readTerm u (PERU (result R)) e (suc x)
        in Bind j a b n (Lam meta body) , RbNLet la lb ln p lhs , RbNLet ra rb rn q rhs
    in related (ETmBindN l (runₗ D) (runₗ R) f) (ETmBindN r (runᵣ D) (runᵣ R) g)
               (Readback.reflectNe u (result R) frame)

validBind : Γ ⊨ A ≡ B → Γ ⊨ X ≡ Y → Γ ⊨ t ≡ t′ ∷ Free j A → Γ ⊨ k ≡ k′ ∷ Cont A X →
  Γ ⊨ Bind j A X t k ≡ Bind j B Y t′ k′ ∷ X
validBind {j = j} (u , d) (v , x) (_ , p) (_ , q) = v , λ e → let
    D = raiseAt (u₁⊆u₁⊔u₂ {u₂ = v}) (d e)
    R = raiseAt (u₂⊆u₁⊔u₂ {u₁ = u}) (x e)
    module S = Sequencing {j = j} D R
    atType T (related l r h) = p e
    atType K (related f g act) = q e
    related b c h′ = S.run (related l r (retypeₗ T S.producer h))
                            (related f g (retypeₗ K S.continuation act))
    XX = leftTypes x e
  in atType XX (related b c (retypeₗ R XX h′))
