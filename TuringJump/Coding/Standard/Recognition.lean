module

public import TuringJump.Coding.Standard.Successor
public import TuringJump.Coding.Relations.Decoding

/-! # Recognizing standard successor domains through actual subset codes

The induction quantifier ranges over finite degree tuples. Actual countable
relation coding proves that this ranges over every subset of the decoded
domain, which is itself countable. Standardness is consequently proved,
rather than placed in a code field.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Coding

/-- Every coded inductive subset of the decoded successor domain is the domain. -/
def CodeSubsetInduction (domain : RelationCode 1) (successor : RelationCode 2)
    (zero : ClassicalDegree) : Prop :=
  ∀ subset : RelationCode 1,
    (∀ x, decodedUnary subset x → decodedUnary domain x) →
    decodedUnary subset zero →
    (∀ x y, decodedUnary domain x → decodedUnary domain y →
      decodedBinary successor x y → decodedUnary subset x → decodedUnary subset y) →
    ∀ x, decodedUnary domain x → decodedUnary subset x

abbrev DecodedDomain (domain : RelationCode 1) := {x : ClassicalDegree // decodedUnary domain x}

/-- Actual coding of arbitrary subsets upgrades finite-tuple induction to
full subset induction, without an internal-model truth assumption. -/
theorem CodeSubsetInduction.fullSubsetInduction
    (domain : RelationCode 1) (successor : RelationCode 2)
    (zero : DecodedDomain domain) (next : DecodedDomain domain → DecodedDomain domain)
    (hgraph : ∀ x y, decodedBinary successor x.1 y.1 ↔ next x = y)
    (hind : CodeSubsetInduction domain successor zero.1) :
    FullSubsetInduction zero next := by
  intro S hzero hstep
  let T : Set ClassicalDegree := Subtype.val '' S
  have hT : T ⊆ {x | decodedUnary domain x} := by
    rintro x ⟨a,_,rfl⟩
    exact a.2
  obtain ⟨p,hp⟩ := exists_code_of_decoded_subset domain T hT
  have hpDomain : ∀ x, decodedUnary p x → decodedUnary domain x :=
    fun x hx => hT ((hp x).mp hx)
  have hpZero : decodedUnary p zero.1 := (hp _).mpr ⟨zero,hzero,rfl⟩
  have hpStep : ∀ x y, decodedUnary domain x → decodedUnary domain y →
      decodedBinary successor x y → decodedUnary p x → decodedUnary p y := by
    intro x y hx hy hxy hpx
    obtain ⟨a,ha,he⟩ := (hp x).mp hpx
    let b : DecodedDomain domain := ⟨y,hy⟩
    have hab : next a = b := (hgraph a b).mp (by simpa only [he] using hxy)
    have hb : b ∈ S := hab ▸ hstep a ha
    exact (hp y).mpr ⟨b,hb,rfl⟩
  have hall := hind p hpDomain hpZero hpStep
  intro a
  obtain ⟨b,hb,he⟩ := (hp a.1).mp (hall a.1 a.2)
  have hba : b = a := Subtype.ext he
  exact hba ▸ hb

/-- Construct the standard Nat bijection for any concrete decoded Peano
successor structure satisfying finite-code induction. -/
noncomputable def standardDecodedDomainEquiv
    (domain : RelationCode 1) (successor : RelationCode 2)
    (zero : DecodedDomain domain) (next : DecodedDomain domain → DecodedDomain domain)
    (hgraph : ∀ x y, decodedBinary successor x.1 y.1 ↔ next x = y)
    (hinj : Function.Injective next) (hzero : ∀ x, next x ≠ zero)
    (hind : CodeSubsetInduction domain successor zero.1) :
    ℕ ≃ DecodedDomain domain :=
  standardSuccessorEquiv zero next hinj hzero
    (hind.fullSubsetInduction domain successor zero next hgraph)

/-- Actual standard presentations satisfy the finite-code induction predicate. -/
theorem codeSubsetInduction_of_standard
    (domain : RelationCode 1) (successor : RelationCode 2)
    (e : ℕ ≃ DecodedDomain domain)
    (hgraph : ∀ n, decodedBinary successor (e n).1 (e (n+1)).1) :
    CodeSubsetInduction domain successor (e 0).1 := by
  intro p hsub hzero hstep x hx
  have hn : ∀ n, decodedUnary p (e n).1 := by
    intro n
    induction n with
    | zero => exact hzero
    | succ n ih => exact hstep _ _ (e n).2 (e (n+1)).2 (hgraph n) ih
  obtain ⟨n,he⟩ := e.surjective (⟨x,hx⟩ : DecodedDomain domain)
  have hxe : (e n).val = x := congrArg Subtype.val he
  rw [← hxe]
  exact hn n

end TuringJump.Coding
