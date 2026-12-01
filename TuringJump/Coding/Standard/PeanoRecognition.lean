module

public import TuringJump.Coding.Standard.Recognition

/-! # Constructing the successor data from finite relational Peano axioms -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Coding

/-- Literal relational Peano successor axioms, with all quantifiers restricted
to the decoded domain. These involve no function or standardness field. -/
def SuccessorAxioms (domain : RelationCode 1) (successor : RelationCode 2)
    (zero : ClassicalDegree) : Prop :=
  decodedUnary domain zero ∧
  (∀ x, decodedUnary domain x →
    ∃! y, decodedUnary domain y ∧ decodedBinary successor x y) ∧
  (∀ x, decodedUnary domain x → ¬ decodedBinary successor x zero) ∧
  (∀ x y w, decodedUnary domain x → decodedUnary domain y → decodedUnary domain w →
    decodedBinary successor x w → decodedBinary successor y w → x = y)

/-- The actual total successor function is constructed from unique graph
successors. It is not supplied as an assumed object with desired properties. -/
theorem exists_successor_of_axioms (domain : RelationCode 1) (successor : RelationCode 2)
    (zero : ClassicalDegree) (h : SuccessorAxioms domain successor zero) :
    ∃ next : DecodedDomain domain → DecodedDomain domain,
      (∀ x y, decodedBinary successor x.1 y.1 ↔ next x = y) ∧
      Function.Injective next ∧ ∀ x, next x ≠ (⟨zero,h.1⟩ : DecodedDomain domain) := by
  classical
  have hex (x : DecodedDomain domain) :
      ∃! y : DecodedDomain domain, decodedBinary successor x.1 y.1 := by
    obtain ⟨y,hy,hunique⟩ := h.2.1 x.1 x.2
    refine ⟨⟨y,hy.1⟩,hy.2,?_⟩
    intro z hz
    exact Subtype.ext (hunique z.1 ⟨z.2,hz⟩)
  have he (x : DecodedDomain domain) :
      ∃ y : DecodedDomain domain, decodedBinary successor x.1 y.1 := (hex x).exists
  choose next hnext using he
  have hunique (x y : DecodedDomain domain) (hy : decodedBinary successor x.1 y.1) :
      next x = y := by
    obtain ⟨u,hu,huniq⟩ := hex x
    exact (huniq (next x) (hnext x)).trans (huniq y hy).symm
  refine ⟨next,?_,?_,?_⟩
  · intro x y
    exact ⟨hunique x y,fun he => he ▸ hnext x⟩
  · intro x y he
    apply Subtype.ext
    apply h.2.2.2 x.1 y.1 (next x).1 x.2 y.2 (next x).2 (hnext x)
    rw [he]
    exact hnext y
  · intro x he
    apply h.2.2.1 x.1 x.2
    have hh := hnext x
    rw [he] at hh
    exact hh

/-- Finite relation-code axioms plus finite-tuple subset induction recognize
the genuine standard successor structure, with a constructed Nat isomorphism. -/
theorem exists_standard_decoded_successor (domain : RelationCode 1)
    (successor : RelationCode 2) (zero : ClassicalDegree)
    (h : SuccessorAxioms domain successor zero)
    (hind : CodeSubsetInduction domain successor zero) :
    ∃ e : ℕ ≃ DecodedDomain domain,
      (e 0).1 = zero ∧ ∀ n, decodedBinary successor (e n).1 (e (n+1)).1 := by
  obtain ⟨next,hgraph,hinj,hzero⟩ := exists_successor_of_axioms domain successor zero h
  let z : DecodedDomain domain := ⟨zero,h.1⟩
  let e := standardDecodedDomainEquiv domain successor z next hgraph hinj hzero hind
  refine ⟨e,rfl,?_⟩
  intro n
  exact (hgraph (e n) (e (n+1))).mpr rfl

/-- Genuine standard graph presentations satisfy the literal successor axioms. -/
theorem successorAxioms_of_standard (domain : RelationCode 1)
    (successor : RelationCode 2) (e : ℕ ≃ DecodedDomain domain)
    (hgraph : ∀ m n, decodedBinary successor (e m).1 (e n).1 ↔ n = m+1) :
    SuccessorAxioms domain successor (e 0).1 := by
  have hrep (x : ClassicalDegree) (hx : decodedUnary domain x) :
      ∃ n, (e n).1 = x := by
    obtain ⟨n,hn⟩ := e.surjective (⟨x,hx⟩ : DecodedDomain domain)
    exact ⟨n,congrArg Subtype.val hn⟩
  refine ⟨(e 0).2,?_,?_,?_⟩
  · intro x hx
    obtain ⟨m,hm⟩ := hrep x hx
    refine ⟨(e (m+1)).1,⟨(e (m+1)).2,?_⟩,?_⟩
    · simpa only [hm] using (hgraph m (m+1)).mpr rfl
    · intro y hy
      obtain ⟨n,hn⟩ := hrep y hy.1
      have he : n = m+1 := (hgraph m n).mp (by simpa only [hm,hn] using hy.2)
      exact hn.symm.trans (congrArg (fun k => (e k).1) he)
  · intro x hx hr
    obtain ⟨m,hm⟩ := hrep x hx
    have he : 0 = m+1 := (hgraph m 0).mp (by simpa only [hm] using hr)
    omega
  · intro x y w hx hy hw hxy hyw
    obtain ⟨m,hm⟩ := hrep x hx
    obtain ⟨n,hn⟩ := hrep y hy
    obtain ⟨k,hk⟩ := hrep w hw
    have hk₀ : k = m+1 := (hgraph m k).mp (by simpa only [hm,hk] using hxy)
    have hk₁ : k = n+1 := (hgraph n k).mp (by simpa only [hn,hk] using hyw)
    have hmn : m = n := by omega
    exact hm.symm.trans ((congrArg (fun k => (e k).1) hmn).trans hn)

end TuringJump.Coding
