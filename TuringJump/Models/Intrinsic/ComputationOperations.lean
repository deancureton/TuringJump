module

public import TuringJump.Models.Arithmetic.ArithmeticFormula

/-! # Intrinsic finite membership templates for the four computation builtins -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language
open Coding.PrimitiveCode

/-- Both arguments are guarded, so no nonnumeric graph members are accepted. -/
def intrinsicSuccessorFormula {α : Type} (w x y : α) : membershipLanguage.Formula α :=
  memFormula x w ⊓ (memFormula y w ⊓ setSuccessorFormula x y)

/-- An inverse coordinate is selected by an existential numeric partner. -/
noncomputable def intrinsicProjectionFormula {α : Type} (w z a m : α)
    (right : Bool) (x y : α) : membershipLanguage.Formula α :=
  (if right then
    numericPairingFormula (Sum.inl w) (Sum.inl z) (Sum.inl a) (Sum.inl m)
      (Sum.inr ()) (Sum.inl y) (Sum.inl x)
   else numericPairingFormula (Sum.inl w) (Sum.inl z) (Sum.inl a) (Sum.inl m)
      (Sum.inl y) (Sum.inr ()) (Sum.inl x)).iExs Unit

/-- One is expressed by actual set successor of zero, with both oracle branches. -/
def intrinsicOracleFormula {α : Type} (w z Y x y : α) : membershipLanguage.Formula α :=
  memFormula x w ⊓ (memFormula y w ⊓
    ((memFormula x Y ⊓ setSuccessorFormula z y) ⊔
      ((memFormula x Y).not ⊓ (Term.var y).equal (Term.var z))))

private theorem guarded_unary_iff (f : ℕ → ℕ) (v : Fin 2 → SetUniverse)
    (R : SetUniverse → SetUniverse → Prop)
    (hR : ∀ n k, R (finiteOrdinal n) (finiteOrdinal k) ↔ k = f n) :
    ((v 0).value ∈ omega.value ∧ (v 1).value ∈ omega.value ∧ R (v 0) (v 1)) ↔
      ∃ b : Fin 2 → ℕ, (∀ j, v j = finiteOrdinal (b j)) ∧ b 1 = f (b 0) := by
  constructor
  · rintro ⟨hx,hy,hr⟩
    obtain ⟨n,hn⟩ := (mem_omega_iff (v 0)).mp hx
    obtain ⟨k,hk⟩ := (mem_omega_iff (v 1)).mp hy
    refine ⟨![n,k],?_,(hR n k).mp (by rw [hn,hk]; exact hr)⟩
    intro j
    fin_cases j
    · exact hn.symm
    · exact hk.symm
  · rintro ⟨b,hb,h⟩
    rw [hb 0,hb 1]
    exact ⟨finiteOrdinal_mem_omega _,finiteOrdinal_mem_omega _,(hR _ _).mpr h⟩

theorem intrinsicSuccessorFormula_spec {α : Type} (w z a m : α) (v : α → SetUniverse)
    (h : (arithmeticGraphAxiomsFormula w z a m).Realize v) (b : Fin 2 → SetUniverse) :
    (intrinsicSuccessorFormula (Sum.inl w) (Sum.inr 0) (Sum.inr 1)).Realize (Sum.elim v b) ↔
      ∃ t : Fin 2 → ℕ, (∀ j, b j = finiteOrdinal (t j)) ∧ t 1 = Nat.succ (t 0) := by
  have hw := ((realize_arithmeticGraphAxiomsFormula w z a m v).mp h).recognize _ _ _ _
  simp only [intrinsicSuccessorFormula,Formula.realize_inf,realize_memFormula,
    realize_setSuccessorFormula,Sum.elim_inl,Sum.elim_inr,hw.1]
  exact guarded_unary_iff Nat.succ b SetSuccessor setSuccessor_finiteOrdinal_iff

private theorem projection_realize {α : Type} (w z a m x y : α) (right : Bool)
    (v : α → SetUniverse) :
    (intrinsicProjectionFormula w z a m right x y).Realize v ↔
      ∃ p : SetUniverse, if right then NaturalPairingRelation (v w) (v a) (v m) p (v y) (v x)
        else NaturalPairingRelation (v w) (v a) (v m) (v y) p (v x) := by
  cases right <;>
    simp only [intrinsicProjectionFormula,Bool.false_eq_true,↓reduceIte,
      Formula.realize_iExs,realize_numericPairingFormula,Sum.elim_inl,Sum.elim_inr]
  all_goals constructor
  all_goals first | (rintro ⟨p,hp⟩; exact ⟨p (),hp⟩) | (rintro ⟨p,hp⟩; exact ⟨fun _ => p,hp⟩)

private theorem projection_relation_iff (w z a m : SetUniverse)
    (h : ActualArithmeticGraphAxioms w z a m) (right : Bool) (x y : SetUniverse) :
    (∃ p : SetUniverse, if right then NaturalPairingRelation w a m p y x
      else NaturalPairingRelation w a m y p x) ↔
    x.value ∈ omega.value ∧ y.value ∈ omega.value ∧
      (∃ n k, x = finiteOrdinal n ∧ y = finiteOrdinal k ∧
        k = if right then n.unpair.2 else n.unpair.1) := by
  constructor
  · rintro ⟨p,hp⟩
    cases right <;> simp only [Bool.false_eq_true,↓reduceIte] at hp ⊢
    · obtain ⟨b,hb,he⟩ := (h.pairing_iff w z a m ![y,p,x]).mp hp
      refine ⟨by simpa only [show x = finiteOrdinal (b 2) from hb 2] using finiteOrdinal_mem_omega (b 2),
        by simpa only [show y = finiteOrdinal (b 0) from hb 0] using finiteOrdinal_mem_omega (b 0),b 2,b 0,hb 2,hb 0,?_⟩
      rw [he,Nat.unpair_pair]
    · obtain ⟨b,hb,he⟩ := (h.pairing_iff w z a m ![p,y,x]).mp hp
      refine ⟨by simpa only [show x = finiteOrdinal (b 2) from hb 2] using finiteOrdinal_mem_omega (b 2),
        by simpa only [show y = finiteOrdinal (b 1) from hb 1] using finiteOrdinal_mem_omega (b 1),b 2,b 1,hb 2,hb 1,?_⟩
      rw [he,Nat.unpair_pair]
  · rintro ⟨_,_,n,k,rfl,rfl,hk⟩
    cases right <;> simp only [Bool.false_eq_true,↓reduceIte] at hk ⊢
    · refine ⟨finiteOrdinal n.unpair.2,?_⟩
      rw [hk]
      exact (h.pairing_finiteOrdinal_iff w z a m _ _ _).mpr (Nat.pair_unpair n).symm
    · refine ⟨finiteOrdinal n.unpair.1,?_⟩
      rw [hk]
      exact (h.pairing_finiteOrdinal_iff w z a m _ _ _).mpr (Nat.pair_unpair n).symm

theorem intrinsicProjectionFormula_spec {α : Type} (w z a m : α) (v : α → SetUniverse)
    (h : (arithmeticGraphAxiomsFormula w z a m).Realize v) (right : Bool)
    (b : Fin 2 → SetUniverse) :
    (intrinsicProjectionFormula (Sum.inl w) (Sum.inl z) (Sum.inl a) (Sum.inl m)
      right (Sum.inr 0) (Sum.inr 1)).Realize (Sum.elim v b) ↔
      ∃ t : Fin 2 → ℕ, (∀ j, b j = finiteOrdinal (t j)) ∧
        t 1 = if right then (t 0).unpair.2 else (t 0).unpair.1 := by
  rw [projection_realize]
  change (∃ p, if right then NaturalPairingRelation (v w) (v a) (v m) p (b 1) (b 0)
    else NaturalPairingRelation (v w) (v a) (v m) (b 1) p (b 0)) ↔ _
  rw [projection_relation_iff (v w) (v z) (v a) (v m)
    ((realize_arithmeticGraphAxiomsFormula w z a m v).mp h)]
  apply guarded_unary_iff (fun n => if right then n.unpair.2 else n.unpair.1) b
    (fun x y => ∃ n k, x = finiteOrdinal n ∧ y = finiteOrdinal k ∧
      k = if right then n.unpair.2 else n.unpair.1)
  intro n k
  constructor
  · rintro ⟨n',k',hn,hk,he⟩
    have en := finiteOrdinal_injective hn
    have ek := finiteOrdinal_injective hk
    simpa [← en,← ek] using he
  · intro he
    exact ⟨n,k,rfl,rfl,he⟩

theorem intrinsicOracleFormula_spec {α : Type} (w z a m Y : α) (v : α → SetUniverse)
    (h : (arithmeticGraphAxiomsFormula w z a m).Realize v) (b : Fin 2 → SetUniverse) :
    (intrinsicOracleFormula (Sum.inl w) (Sum.inl z) (Sum.inl Y)
      (Sum.inr 0) (Sum.inr 1)).Realize (Sum.elim v b) ↔
      ∃ t : Fin 2 → ℕ, (∀ j, b j = finiteOrdinal (t j)) ∧
        t 1 = characteristic (setTrace (v Y).value) (t 0) := by
  classical
  obtain ⟨hw,hz,_⟩ := ((realize_arithmeticGraphAxiomsFormula w z a m v).mp h).recognize _ _ _ _
  simp only [intrinsicOracleFormula,Formula.realize_inf,Formula.realize_sup,
    Formula.realize_not,Formula.realize_equal,Term.realize_var,realize_memFormula,
    realize_setSuccessorFormula,Sum.elim_inl,Sum.elim_inr,hw,hz]
  apply guarded_unary_iff (characteristic (setTrace (v Y).value)) b
    (fun x y => (x.value ∈ (v Y).value ∧ SetSuccessor (finiteOrdinal 0) y) ∨
      (x.value ∉ (v Y).value ∧ y = finiteOrdinal 0))
  intro n k
  rw [setSuccessor_finiteOrdinal_iff]
  simp only [finiteOrdinal_injective.eq_iff]
  by_cases hn : (finiteOrdinal n).value ∈ (v Y).value <;>
    simp [characteristic,setTrace,hn]

/-- The four fixed operations need only the literal arithmetic parameters and Y. -/
noncomputable def intrinsicBuiltinTemplate {α : Type} (w z a m Y : α) (i : Fin 4) :
    membershipLanguage.Formula (α ⊕ Fin 2) :=
  if i = 0 then intrinsicSuccessorFormula (Sum.inl w) (Sum.inr 0) (Sum.inr 1)
  else if i = 1 then intrinsicProjectionFormula (Sum.inl w) (Sum.inl z)
    (Sum.inl a) (Sum.inl m) false (Sum.inr 0) (Sum.inr 1)
  else if i = 2 then intrinsicProjectionFormula (Sum.inl w) (Sum.inl z)
    (Sum.inl a) (Sum.inl m) true (Sum.inr 0) (Sum.inr 1)
  else intrinsicOracleFormula (Sum.inl w) (Sum.inl z) (Sum.inl Y) (Sum.inr 0) (Sum.inr 1)

/-- Compilation correctness for arbitrary programs and assignments on every ambient tuple. -/
theorem intrinsicBuiltinTemplate_spec {α : Type} (w z a m Y : α) (v : α → SetUniverse)
    (h : (arithmeticGraphAxiomsFormula w z a m).Realize v)
    (c : Coding.PrimitiveCode) (F : Assignment c) (i : Fin 4) (b : Fin 2 → SetUniverse) :
    (intrinsicBuiltinTemplate w z a m Y i).Realize (Sum.elim v b) ↔
      ∃ t : Fin 2 → ℕ, (∀ j, b j = finiteOrdinal (t j)) ∧
        t 1 = semanticAssignment c (characteristic (setTrace (v Y).value)) F (Sum.inr i) (t 0) := by
  fin_cases i
  · exact intrinsicSuccessorFormula_spec w z a m v h b
  · exact intrinsicProjectionFormula_spec w z a m v h false b
  · exact intrinsicProjectionFormula_spec w z a m v h true b
  · exact intrinsicOracleFormula_spec w z a m Y v h b

end TuringJump.Models
