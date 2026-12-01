module

public import TuringJump.Coding.Persistent.Automorphism
public import TuringJump.Coding.Arithmetic.JumpIdeal
public import TuringJump.Coding.Ideals.AutomorphismDetermination
public import TuringJump.Coding.Arithmetic.Genericity
public import TuringJump.Coding.Relations.FunctionPresentation

/-! Actual arithmetic presentations of persistent original ideal automorphisms.
The lower transported-code construction retains the entire original family. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding
open ClassicalDegree OrderLanguage

private theorem ofSet_jumpOracle_iterate (A : Set ℕ) (n : ℕ) :
    ofSet (jumpOracle n A) = (jump^[n]) (ofSet A) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact congrArg jump ih

private theorem transported_enumeration_graph
    (K : Order.Ideal ClassicalDegree) (sigma : K ≃o K)
    (X : ℕ → Set ℕ) (name : ℕ → K) (hname : ∀ n, (name n).val = ofSet (X n))
    (low : ℕ → K) (hlow : ∀ n, (low n).val = LowArithmetic.degree n)
    (p : RelationParams 2 → K)
    (hp : ∀ d e, decodedBinary (Subtype.val ∘ p) d e ↔
      ∃ n, d = LowArithmetic.degree n ∧ e = ofSet (X n)) (n : ℕ) (y : ClassicalDegree) :
    decodedBinary (Subtype.val ∘ sigma ∘ p) (sigma (low n)).val y ↔
      y = (sigma (name n)).val := by
  constructor
  · intro h
    have hy : y ∈ K := K.lower
      (decodedRelation_bound 2 _ (fun i => if i=0 then (sigma (low n)).val else y) h 1)
      (sigma (p (Sum.inl 0))).property
    let yK : K := ⟨y,hy⟩
    have ht := decodedRelation_idealOrderIso (K : Set ClassicalDegree)
      (fun _ _ hxy hy => K.lower hxy hy) (fun _ hx _ hy => K.sup_mem hx hy) sigma 2 p
      (fun i => if i=0 then low n else sigma.symm yK)
    have hold : decodedBinary (Subtype.val ∘ p) (LowArithmetic.degree n) (sigma.symm yK).val := by
      have hh := ht.mpr (by simpa [decodedBinary,Function.comp_def,apply_ite,yK] using h)
      simpa only [decodedBinary,Function.comp_def,apply_ite,hlow] using hh
    obtain ⟨m,he,hm⟩ := (hp _ _).mp hold
    have hnm := LowArithmetic.degree_injective he
    subst m
    have heq : sigma.symm yK = name n := Subtype.ext (hm.trans (hname n).symm)
    have heq' := congrArg (fun a : K => (sigma a).val) heq
    simpa only [sigma.apply_symm_apply] using heq'
  · intro h
    subst y
    have hh := (hp _ _).mpr ⟨n,hlow n,hname n⟩
    have ht := decodedRelation_idealOrderIso (K : Set ClassicalDegree)
      (fun _ _ hxy hy => K.lower hxy hy) (fun _ hx _ hy => K.sup_mem hx hy) sigma 2 p
      (fun i => if i=0 then low n else name n)
    have hbase : decodedRelation 2 (Subtype.val ∘ p)
        (Subtype.val ∘ (fun i : Fin 2 => if i=0 then low n else name n)) := by
      simpa [decodedBinary,Function.comp_def,apply_ite] using hh
    simpa [decodedBinary,Function.comp_def,apply_ite] using ht.mp hbase

/-- Every automorphism of the actual finite-jump ideal admits an actual joint arithmetic family on
the original uniformly computed sequence. -/
theorem exists_arithmetic_idealAut_presentation
    (A : Set ℕ) (X : ℕ → Set ℕ)
    (hX : ComputableIn {oracle A} (fun p : ℕ × ℕ => characteristic (X p.1) p.2))
    (sigma : arithmeticJumpIdeal (ofSet A) ≃o arithmeticJumpIdeal (ofSet A)) :
    ∃ (r : ℕ) (Y : ℕ → Set ℕ),
      ComputableIn {oracle (jumpOracle r A)} (fun p : ℕ × ℕ => characteristic (Y p.1) p.2) ∧
      ∀ n, ofSet (Y n) = (sigma
        (idealFamilyName A X hX (arithmeticJumpIdeal (ofSet A))
          (self_mem_arithmeticJumpIdeal _) n)).val := by
  let K := arithmeticJumpIdeal (ofSet A)
  have hzK : jump ⊥ ∈ K := jump_mem_arithmeticJumpIdeal K.bot_mem
  have mem {d : ClassicalDegree} (hd : d ≤ jump (ofSet (∅ : Set ℕ))) : d ∈ K := K.lower hd hzK
  let low (n : ℕ) : K := ⟨LowArithmetic.degree n,mem (LowArithmetic.degree_le_firstJump n)⟩
  let name := idealFamilyName A X hX K (self_mem_arithmeticJumpIdeal _)
  let qD : RelationParams 1 → K := fun j =>
    ⟨LowArithmetic.domainParameters j,mem (LowArithmetic.domainParameters_le j)⟩
  let qS : RelationParams 2 → K := fun j =>
    ⟨LowArithmetic.successorParameters j,mem (LowArithmetic.successorParameters_le j)⟩
  obtain ⟨p,hp,hgraph⟩ := exists_bounded_idealEnumeration_code A X hX
  let qG : RelationParams 2 → K := fun j => ⟨p j,⟨2,hp j⟩⟩
  let D : RelationCode 1 := Subtype.val ∘ sigma ∘ qD
  let S : RelationCode 2 := Subtype.val ∘ sigma ∘ qS
  let G : RelationCode 2 := Subtype.val ∘ sigma ∘ qG
  let e : ℕ ≃ DecodedDomain D := LowArithmetic.lowDegreeEquiv.trans
    (decodedDomainIdealOrderIso (K : Set ClassicalDegree)
      (fun _ _ hxy hy => K.lower hxy hy) (fun _ hx _ hy => K.sup_mem hx hy) sigma qD)
  have he (n : ℕ) : (e n).val = (sigma (low n)).val := rfl
  have hs (m n : ℕ) : decodedBinary S (e m).val (e n).val ↔ n=m+1 := by
    have ht := decodedRelation_idealOrderIso (K : Set ClassicalDegree)
      (fun _ _ hxy hy => K.lower hxy hy) (fun _ hx _ hy => K.sup_mem hx hy) sigma 2 qS
      (fun i => if i=0 then low m else low n)
    have hbefore : decodedRelation 2 (Subtype.val ∘ qS)
        (Subtype.val ∘ (fun i : Fin 2 => if i=0 then low m else low n)) ↔ n=m+1 := by
      simpa [decodedBinary,Function.comp_def,apply_ite,low,qS] using LowArithmetic.decoded_successor m n
    have hboth := ht.symm.trans hbefore
    simpa [S,decodedBinary,Function.comp_def,apply_ite,he] using hboth
  have hG (n : ℕ) (y : ClassicalDegree) : decodedBinary G (e n).val y ↔ y=(sigma (name n)).val := by
    exact transported_enumeration_graph K sigma X name (fun _ => rfl) low (fun _ => rfl) qG hgraph n y
  let q : (RelationParams 1) ⊕ ((RelationParams 2) ⊕ (RelationParams 2)) → K :=
    Sum.elim qD (Sum.elim qS qG)
  obtain ⟨r,hr⟩ := exists_common_arithmeticJump_bound (ofSet A) (sigma ∘ q)
  have hD j : D j ≤ ofSet (jumpOracle r A) := by
    rw [ofSet_jumpOracle_iterate]
    exact hr (Sum.inl j)
  have hS j : S j ≤ ofSet (jumpOracle r A) := by
    rw [ofSet_jumpOracle_iterate]
    exact hr (Sum.inr (Sum.inl j))
  have hGbound j : G j ≤ ofSet (jumpOracle r A) := by
    rw [ofSet_jumpOracle_iterate]
    exact hr (Sum.inr (Sum.inr j))
  obtain ⟨Y,hY,hval⟩ := exists_joint_representatives_of_standard_graph
    (jumpOracle r A) D S G hD hS hGbound e hs (fun n => (sigma (name n)).val) hG
  refine ⟨5+r,Y,?_,hval⟩
  simpa only [jumpOracle_add] using hY

end TuringJump.Coding

namespace TuringJump.ClassicalDegree
open Coding

/-- Source4.1.8: any actual uniformly A-computed presentation of an original ideal computes a
joint arithmetic presentation of every persistent automorphism. The entire output family has one
program at one finite jump of A. -/
theorem Persistent.exists_arithmetic_presentation
    {I : Order.Ideal ClassicalDegree} {rho : I ≃o I} (hp : Persistent rho)
    (hz : jump ⊥ ∈ I) (A : Set ℕ) (X : ℕ → Set ℕ)
    (hX : ComputableIn {oracle A} (fun p : ℕ × ℕ => characteristic (X p.1) p.2))
    (hRange : Set.range (fun n => ofSet (X n)) = (I : Set ClassicalDegree)) :
    ∃ (r : ℕ) (Y : ℕ → Set ℕ),
      ComputableIn {oracle (jumpOracle r A)} (fun p : ℕ × ℕ => characteristic (Y p.1) p.2) ∧
      ∀ n (hn : ofSet (X n) ∈ I), ofSet (Y n) = (rho ⟨ofSet (X n),hn⟩).val := by
  let K := arithmeticJumpIdeal (ofSet A)
  have hA : ofSet A ∈ K := self_mem_arithmeticJumpIdeal _
  have hIK : I ≤ K := by
    intro x hx
    have hx' : x ∈ Set.range (fun n => ofSet (X n)) := by
      rw [hRange]
      exact hx
    obtain ⟨n,rfl⟩ := hx'
    exact (idealFamilyName A X hX K hA n).property
  obtain ⟨sigma,hsigma⟩ := hp.exists_jumpIdeal_extension hz K
    (countable_arithmeticJumpIdeal _) hIK (fun _ hx => jump_mem_arithmeticJumpIdeal hx)
  obtain ⟨r,Y,hY,hval⟩ := exists_arithmetic_idealAut_presentation A X hX sigma
  refine ⟨r,Y,hY,fun n hn => ?_⟩
  exact (hval n).trans (hsigma ⟨ofSet (X n),hn⟩)

end TuringJump.ClassicalDegree
