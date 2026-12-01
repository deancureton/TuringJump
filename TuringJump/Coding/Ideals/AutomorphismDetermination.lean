module

public import TuringJump.Coding.Ideals.EnumerationCode
public import TuringJump.Coding.Ideals.AutomorphismArithmeticBound

/-! Finite determination of actual ideal automorphisms on a uniformly computed
family. All coding parameters are constructed from the original hypotheses. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding
open ClassicalDegree OrderLanguage

/-- The original family, as elements of the original ideal. -/
def idealFamilyName (A : Set ℕ) (X : ℕ → Set ℕ)
    (hX : ComputableIn {oracle A} (fun p : ℕ × ℕ => characteristic (X p.1) p.2))
    (K : Order.Ideal ClassicalDegree) (hA : ofSet A ∈ K) (n : ℕ) : K :=
  ⟨ofSet (X n), K.lower (show ofSet (X n) ≤ ofSet A from by
    have hc := computableIn_comp_general hX
      ((Primrec.const n).pair (Primrec.id (α := ℕ))).computableIn
    exact hc) hA⟩

private theorem fixed_relation (K : Order.Ideal ClassicalDegree) (tau : K ≃o K)
    (n : ℕ) (p : RelationParams n → K) (hp : ∀ j, tau (p j) = p j)
    (v : Fin n → K) :
    decodedRelation n (Subtype.val ∘ p) (Subtype.val ∘ v) ↔
      decodedRelation n (Subtype.val ∘ p) (Subtype.val ∘ tau ∘ v) := by
  have ht := decodedRelation_idealOrderIso (K : Set ClassicalDegree)
    (fun _ _ hxy hy => K.lower hxy hy) (fun _ hx _ hy => K.sup_mem hx hy) tau n p v
  convert ht using 1
  apply Iff.of_eq
  congr 1
  funext j
  exact (congrArg Subtype.val (hp j)).symm

/-- Fixing actual zero, successor and enumeration codes fixes the original family.
Global specifications control every ambient witness, not just selected names. -/
theorem idealAutomorphism_fixes_family_of_codes
    (K : Order.Ideal ClassicalDegree) (tau : K ≃o K)
    (X : ℕ → Set ℕ) (name : ℕ → K) (hname : ∀ n, (name n).val = ofSet (X n))
    (low : ℕ → K) (hlow : ∀ n, (low n).val = LowArithmetic.degree n)
    (z : RelationParams 1 → K) (hz : Subtype.val ∘ z = LowArithmetic.zeroParameters)
    (s : RelationParams 2 → K) (hs : Subtype.val ∘ s = LowArithmetic.successorParameters)
    (p : RelationParams 2 → K)
    (hp : ∀ d e, decodedBinary (Subtype.val ∘ p) d e ↔
      ∃ n, d = LowArithmetic.degree n ∧ e = ofSet (X n))
    (hfixz : ∀ j, tau (z j) = z j) (hfixs : ∀ j, tau (s j) = s j)
    (hfixp : ∀ j, tau (p j) = p j) : ∀ n, tau (name n) = name n := by
  have hlowfix : ∀ n, tau (low n) = low n := by
    intro n
    induction n with
    | zero =>
      have ht := (fixed_relation K tau 1 z hfixz (fun _ => low 0)).mp
        (show decodedUnary (Subtype.val ∘ z) (low 0).val from by
          rw [hz, hlow]
          simpa [decodedUnary, decodedRelation] using (LowArithmetic.realize_zero 0).mpr rfl)
      change decodedUnary (Subtype.val ∘ z) (tau (low 0)).val at ht
      rw [hz] at ht
      obtain ⟨a,ha,he⟩ := (LowArithmetic.realize_zero_global _).mp ht
      apply Subtype.ext
      have he0 : (tau (low 0)).val = LowArithmetic.degree (a 0) := by simpa using he 0
      exact he0.trans (by rw [ha, hlow])
    | succ n ih =>
      have ht := (fixed_relation K tau 2 s hfixs
        (fun i => if i = 0 then low n else low (n+1))).mp
        (by
          simpa only [decodedBinary, Function.comp_def, apply_ite] using
            (show decodedBinary (Subtype.val ∘ s) (low n).val (low (n+1)).val from by
          rw [hs, hlow, hlow]
          exact (LowArithmetic.decoded_successor n (n+1)).mpr rfl))
      have hv : (Subtype.val ∘ tau ∘ (fun i : Fin 2 => if i = 0 then low n else low (n+1))) =
          (fun i => if i = 0 then (low n).val else (tau (low (n+1))).val) := by
        funext i
        by_cases hi : i = 0 <;> simp [hi, ih]
      rw [hs, hv] at ht
      obtain ⟨a,ha,he⟩ := (LowArithmetic.realize_successor_global _).mp ht
      have hn : n = a 0 := LowArithmetic.degree_injective ((hlow n).symm.trans (by simpa using he 0))
      apply Subtype.ext
      have he1 : (tau (low (n+1))).val = LowArithmetic.degree (a 1) := by simpa using he 1
      exact he1.trans (by rw [ha, ← hn, hlow])
  intro n
  have ht := (fixed_relation K tau 2 p hfixp
    (fun i => if i = 0 then low n else name n)).mp
    (by
      simpa only [decodedBinary, Function.comp_def, apply_ite] using
        (show decodedBinary (Subtype.val ∘ p) (low n).val (name n).val from
      (hp _ _).mpr ⟨n,hlow n,hname n⟩))
  have hv : (Subtype.val ∘ tau ∘ (fun i : Fin 2 => if i = 0 then low n else name n)) =
      (fun i => if i = 0 then (low n).val else (tau (name n)).val) := by
    funext i
    by_cases hi : i = 0 <;> simp [hi, hlowfix]
  rw [hv] at ht
  obtain ⟨m,hm,he⟩ := (hp _ _).mp ht
  have hnm : n = m := LowArithmetic.degree_injective ((hlow n).symm.trans hm)
  apply Subtype.ext
  exact he.trans (by rw [← hnm, hname])

/-- A fixed finite family of actual K-elements determines every image of the original family, for
all automorphisms of K. -/
theorem exists_finite_idealAutomorphism_determination
    (A : Set ℕ) (X : ℕ → Set ℕ)
    (hX : ComputableIn {oracle A} (fun p : ℕ × ℕ => characteristic (X p.1) p.2))
    (K : Order.Ideal ClassicalDegree) (hJump : ∀ x ∈ K, jump x ∈ K)
    (hA : ofSet A ∈ K) :
    ∃ P : Finset K, ∀ rho sigma : K ≃o K,
      (∀ a ∈ P, rho a = sigma a) →
      ∀ n, rho (idealFamilyName A X hX K hA n) =
        sigma (idealFamilyName A X hX K hA n) := by
  classical
  have hzK := hJump ⊥ K.bot_mem
  have mem {d : ClassicalDegree} (hd : d ≤ jump (ofSet (∅ : Set ℕ))) : d ∈ K :=
    K.lower hd hzK
  let low : ℕ → K := fun n => ⟨LowArithmetic.degree n,mem (LowArithmetic.degree_le_firstJump n)⟩
  let z : RelationParams 1 → K := fun j =>
    ⟨LowArithmetic.zeroParameters j,mem (LowArithmetic.zeroParameters_le j)⟩
  let s : RelationParams 2 → K := fun j =>
    ⟨LowArithmetic.successorParameters j,mem (LowArithmetic.successorParameters_le j)⟩
  obtain ⟨p,hp,hreal⟩ := exists_bounded_idealEnumeration_code A X hX
  let q : RelationParams 2 → K := fun j =>
    ⟨p j,K.lower (hp j) (hJump _ (hJump _ hA))⟩
  let P : Finset K := Finset.univ.image z ∪ Finset.univ.image s ∪ Finset.univ.image q
  refine ⟨P,?_⟩
  intro rho sigma hagree
  let tau := rho.trans sigma.symm
  have fix {a : K} (ha : a ∈ P) : tau a = a := by
    change sigma.symm (rho a) = a
    rw [hagree a ha]
    exact sigma.symm_apply_apply a
  have hf := idealAutomorphism_fixes_family_of_codes K tau X
    (idealFamilyName A X hX K hA) (fun _ => rfl) low (fun _ => rfl)
    z rfl s rfl q hreal
    (fun j => fix (by simp [P]))
    (fun j => fix (by simp [P]))
    (fun j => fix (by simp [P]))
  intro n
  have hh := congrArg sigma (hf n)
  exact (sigma.apply_symm_apply _).symm.trans hh

/-- Actual countability of all restrictions to the original uniformly computed
family. The automorphisms need not be persistent or globally extendable. -/
theorem countable_idealAutomorphism_restrictions
    (A : Set ℕ) (X : ℕ → Set ℕ)
    (hX : ComputableIn {oracle A} (fun p : ℕ × ℕ => characteristic (X p.1) p.2))
    (K : Order.Ideal ClassicalDegree) (hK : (K : Set ClassicalDegree).Countable)
    (hJump : ∀ x ∈ K, jump x ∈ K) (hA : ofSet A ∈ K) :
    (Set.range (fun rho : K ≃o K =>
      fun n => (rho (idealFamilyName A X hX K hA n)).val)).Countable := by
  classical
  obtain ⟨P,hP⟩ := exists_finite_idealAutomorphism_determination A X hX K hJump hA
  let : Countable K := hK.to_subtype
  let images (rho : K ≃o K) : ℕ → ClassicalDegree :=
    fun n => (rho (idealFamilyName A X hX K hA n)).val
  let tuples (rho : K ≃o K) : P → K := fun a => rho a.val
  let restriction (t : P → K) : ℕ → ClassicalDegree :=
    if ht : ∃ rho, tuples rho = t then images ht.choose else fun _ => ⊥
  have hr (rho : K ≃o K) : restriction (tuples rho) = images rho := by
    have ht : ∃ sigma, tuples sigma = tuples rho := ⟨rho,rfl⟩
    simp only [restriction, dite_eq_left ht]
    funext n
    apply congrArg Subtype.val
    apply hP ht.choose rho
    intro a ha
    exact congrFun ht.choose_spec ⟨a,ha⟩
  exact (Set.countable_range restriction).mono (by
    rintro f ⟨rho,rfl⟩
    exact ⟨tuples rho,hr rho⟩)

end TuringJump.Coding
