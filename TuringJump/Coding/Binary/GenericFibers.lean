module

public import TuringJump.Coding.Binary.FactorRequirements

/-! Generic fibers for arbitrary countable families of binary dense open sets.
There is no effectiveness assumption on the requirements. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.BinaryGeneric
open Forcing CohenInsertion

/-- The source cylinder can be completed into `D` above the given mask word. -/
def sourceRequirement (D : Set (List Bool)) (v : List Bool) : Set (List Bool) :=
  {s | ∃ w ∈ D, evenWord w <+: s ∧ v <+: oddWord w}

/-- A mask cylinder whose product with the fixed source meets `D`. -/
def fiberRequirement (D : Set (List Bool)) (X : Set ℕ) : Set (List Bool) :=
  {v | ∃ w ∈ D, InitialSegment (evenWord w) (setReal X) ∧ oddWord w <+: v}

private theorem exists_product_word (s v : List Bool) :
    ∃ p : List Bool, s <+: evenWord p ∧ v <+: oddWord p := by
  let G := setJoin (prefixSet s) (prefixSet v)
  let k := 2 * (s.length + v.length)
  refine ⟨realPrefix (setReal G) k, ?_, ?_⟩
  · rw [evenWord_realPrefix, evenPart_join]
    exact (prefixSet_initialSegment s).prefix_realPrefix (by dsimp [k]; omega)
  · rw [oddWord_realPrefix, oddPart_join]
    exact (prefixSet_initialSegment v).prefix_realPrefix (by dsimp [k]; omega)

theorem sourceRequirement_dense {D : Set (List Bool)} (hd : Dense D) (v : List Bool) :
    Dense (sourceRequirement D v) := by
  intro s
  obtain ⟨p,hs,hv⟩ := exists_product_word s v
  obtain ⟨w,hpw,hw⟩ := hd p
  exact ⟨evenWord w, hs.trans (evenWord_prefix hpw), w, hw,
    List.prefix_refl _, hv.trans (oddWord_prefix hpw)⟩

theorem sourceRequirement_open (D : Set (List Bool)) (v : List Bool) :
    Open (sourceRequirement D v) := by
  rintro s t hst ⟨w,hw,hs,hv⟩
  exact ⟨w,hw,hs.trans hst,hv⟩

theorem fiberRequirement_open (D : Set (List Bool)) (X : Set ℕ) :
    Open (fiberRequirement D X) := by
  rintro s t hst ⟨w,hw,hX,hs⟩
  exact ⟨w,hw,hX,hs.trans hst⟩

/-- Every source meeting the countable projection requirements has dense fibers. -/
theorem fiberRequirement_dense {D : Set (List Bool)} {X : Set ℕ}
    (hX : ∀ v, Meets X (sourceRequirement D v)) : Dense (fiberRequirement D X) := by
  intro v
  obtain ⟨k,w,hw,hs,hv⟩ := hX v
  exact ⟨oddWord w, hv, w, hw,
    InitialSegment.of_prefix hs (realPrefix_initialSegment _ _), List.prefix_refl _⟩

theorem initialSegment_join {w : List Bool} {X M : Set ℕ}
    (he : InitialSegment (evenWord w) (setReal X))
    (ho : InitialSegment (oddWord w) (setReal M)) :
    InitialSegment w (setReal (setJoin X M)) := by
  intro j hj
  rcases Nat.even_or_odd j with hj' | hj'
  · obtain ⟨i,rfl⟩ := hj'
    have hi : i < (evenWord w).length := by simp; omega
    have hh := he i hi
    have hb := evenWord_getD w (by simpa using hi)
    simp only [wordBits, List.getD_eq_getElem _ false hi,
      List.getD_eq_getElem _ false (by omega : 2*i < w.length)] at hb
    have heq : setReal (setJoin X M) (2*i) = setReal X i := by
      have h : 2*i = Nat.bit false i := by simp [Nat.two_mul]
      rw [h]
      simp [setReal,setJoin]
    simpa only [Nat.two_mul] using hb.symm.trans (hh.trans heq.symm)
  · obtain ⟨i,rfl⟩ := hj'
    have hi : i < (oddWord w).length := by simp; omega
    have hh := ho i hi
    have hb := oddWord_getD w (by simpa using hi)
    simp only [wordBits, List.getD_eq_getElem _ false hi,
      List.getD_eq_getElem _ false (by omega : 2*i+1 < w.length)] at hb
    have heq : setReal (setJoin X M) (2*i+1) = setReal M i := by
      change setReal (setJoin X M) (Nat.bit true i) = _
      simp [setReal,setJoin]
    exact hb.symm.trans (hh.trans heq.symm)

/-- Meeting the explicit mask fiber meets the original requirement on the join. -/
theorem meets_setJoin {D : Set (List Bool)} (ho : Open D) {X M : Set ℕ}
    (hM : Meets M (fiberRequirement D X)) : Meets (setJoin X M) D := by
  obtain ⟨k,w,hw,hX,hm⟩ := hM
  have hj := initialSegment_join hX
    (InitialSegment.of_prefix hm (realPrefix_initialSegment _ _))
  exact ⟨w.length, ho (hj.prefix_realPrefix le_rfl) hw⟩

/-- A natural-number enumeration of all source projection requirements. -/
def sourceRequirements (Q : ℕ → Set (List Bool)) (i : ℕ) : Set (List Bool) :=
  sourceRequirement (Q i.unpair.1) ((Encodable.decode (α := List Bool) i.unpair.2).getD [])

theorem sourceRequirements_dense {Q : ℕ → Set (List Bool)}
    (hd : ∀ n, Dense (Q n)) (i : ℕ) : Dense (sourceRequirements Q i) :=
  sourceRequirement_dense (hd _) _

theorem sourceRequirements_open (Q : ℕ → Set (List Bool)) (i : ℕ) :
    Open (sourceRequirements Q i) := sourceRequirement_open _ _

/-- Meeting the enumerated family supplies every finite mask cylinder. -/
theorem meets_sourceRequirements {Q : ℕ → Set (List Bool)} {X : Set ℕ}
    (hX : ∀ i, Meets X (sourceRequirements Q i)) (n : ℕ) (v : List Bool) :
    Meets X (sourceRequirement (Q n) v) := by
  simpa [sourceRequirements] using hX (Nat.pair n (Encodable.encode v))

/-- Every source meeting the explicit countable family has dense open mask fibers. -/
theorem generic_fibers {Q : ℕ → Set (List Bool)} {X : Set ℕ}
    (hX : ∀ i, Meets X (sourceRequirements Q i)) (n : ℕ) :
    Dense (fiberRequirement (Q n) X) ∧ Open (fiberRequirement (Q n) X) :=
  ⟨fiberRequirement_dense (meets_sourceRequirements hX n), fiberRequirement_open _ _⟩

private theorem dense_inter {D E : Set (List Bool)} (hd : Dense D) (ho : Open D)
    (he : Dense E) : Dense (D ∩ E) := by
  intro w
  obtain ⟨v,hwv,hv⟩ := hd w
  obtain ⟨t,hvt,ht⟩ := he v
  exact ⟨t,hwv.trans hvt,ho hvt hv,ht⟩

private theorem open_inter {D E : Set (List Bool)} (hd : Open D) (he : Open E) :
    Open (D ∩ E) := by
  intro s t h hm
  exact ⟨hd h hm.1,he h hm.2⟩


/-- For every source meeting the source requirements, actual mask completions
exist in every mask cylinder, with arbitrary additional genericity requirements. -/
theorem exists_generic_mask_extending (start : List Bool)
    (Q B : ℕ → Set (List Bool)) (X : Set ℕ)
    (hX : ∀ i, Meets X (sourceRequirements Q i)) (hQo : ∀ n, Open (Q n))
    (hB : ∀ n, Dense (B n)) (hBo : ∀ n, Open (B n)) :
    ∃ M : Set ℕ, InitialSegment start (setReal M) ∧
      (∀ n, Meets M (B n)) ∧ (∀ n, Meets M (fiberRequirement (Q n) X)) ∧
      ∀ n, Meets (setJoin X M) (Q n) := by
  obtain ⟨M,hstart,hM⟩ := exists_generic_extending start
    (fun n => fiberRequirement (Q n) X ∩ B n)
    (fun n => dense_inter (generic_fibers hX n).1 (generic_fibers hX n).2 (hB n))
    (fun n => open_inter (generic_fibers hX n).2 (hBo n))
  have hf (n) : Meets M (fiberRequirement (Q n) X) := by
    obtain ⟨k,hk⟩ := hM n
    exact ⟨k,hk.1⟩
  refine ⟨M,hstart,?_,hf,fun n => meets_setJoin (hQo n) (hf n)⟩
  intro n
  obtain ⟨k,hk⟩ := hM n
  exact ⟨k,hk.2⟩


end TuringJump.Coding.BinaryGeneric
