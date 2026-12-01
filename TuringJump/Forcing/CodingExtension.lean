module

public import TuringJump.Computability.Encoding
public import TuringJump.Forcing.Extension
public import TuringJump.Forcing.ProtectedOracle
public import TuringJump.Forcing.EffectivePath

/-! # Effective search for the next coding input

The algorithm searches finite applicability and separating prefixes, then appends
one literal axiom to the effective enumeration list.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Forcing.CodingExtension

/-- An actual finite applicability test, reading only the bits of `A` used by
axioms in the decoded finite functional. -/
noncomputable def definedTest (A : Set Nat) (p : Nat × Nat) : Bool :=
  ((FiniteFunctional.enumerationList p.1).map (fun a => (p.2,a))).any
    (fun q => decide (q.2.input = q.1) && initialSegmentTest A q.2.use)

theorem computableIn_definedTest (A : Set Nat) :
    ComputableIn {oracle A} (definedTest A) := by
  let : Inhabited Axiom := ⟨⟨0,false,[]⟩⟩
  have hn : Primrec (fun q : Nat × Axiom => decide (q.2.input = q.1)) :=
    (Primrec.eq.comp (Axiom.primrec_input.comp .snd) .fst).decide
  have hp : ComputableIn {oracle A} (fun q : Nat × Axiom => initialSegmentTest A q.2.use) := computableIn_comp_general
    (computableIn_initialSegment A
      (Functional.computableIn_characteristicReal A (SetReducible.refl A)))
    (Axiom.primrec_use.comp Primrec.snd).computableIn
  have ht := computableIn_comp_general Primrec.and.computableIn
    (computableIn_pair_general hn.computableIn hp)
  have hl : Primrec (fun p : Nat × Nat =>
      (FiniteFunctional.enumerationList p.1).map (fun a => (p.2,a))) :=
    Primrec.list_map (FiniteFunctional.primrec_enumerationList.comp .fst)
      ((Primrec.snd.comp .fst).pair .snd).to₂
  unfold definedTest
  exact computableIn_comp_general (computableIn_list_any ht) hl.computableIn

@[simp] theorem definedTest_eq_true_iff (A : Set Nat) (f n : Nat) :
    definedTest A (f,n) = true ↔
      ∃ v, (FiniteFunctional.functionalOfNat f).Evaluates (characteristicReal A) n v := by
  simp only [definedTest, List.any_eq_true, List.mem_map, Bool.and_eq_true,
    decide_eq_true_eq, initialSegmentTest_eq_true]
  constructor
  · rintro ⟨q, ⟨a, ha, rfl⟩, hn, hp⟩
    exact ⟨a.output, a, by simpa using ha, hn, rfl, hp⟩
  · rintro ⟨v, a, ha, hn, hv, hp⟩
    exact ⟨(n,a), ⟨a, by simpa using ha, rfl⟩, hn, hp⟩

/-- Least search, rather than a choice from the existence theorem. -/
noncomputable def firstUndefinedSearch (A : Set Nat) (f : Nat) : Part Nat :=
  Nat.rfind (fun n => Part.some (!(definedTest A (f,n))))

theorem recursiveIn_firstUndefinedSearch (A : Set Nat) :
    RecursiveIn {oracle A} (firstUndefinedSearch A) :=
  recursiveIn_rfind_general
    (computableIn_comp_general Primrec.not.computableIn (computableIn_definedTest A))

/-- The same search in the joined oracle used by the coding construction. -/
theorem recursiveIn_firstUndefinedSearch_join (A : Set Nat) (L : List Real) :
    RecursiveIn {oracle (setJoin A (tupleOracle L))} (firstUndefinedSearch A) :=
  recursiveIn_of_setReducible (setReducible_setJoin_left A (tupleOracle L))
    (recursiveIn_firstUndefinedSearch A)

/-- Exact least-undefined semantics of the executable search. -/
theorem mem_firstUndefinedSearch_iff (A : Set Nat) (f n : Nat) :
    n ∈ firstUndefinedSearch A f ↔
      (∀ v, ¬ (FiniteFunctional.functionalOfNat f).Evaluates (characteristicReal A) n v) ∧
      ∀ m < n, ∃ v,
        (FiniteFunctional.functionalOfNat f).Evaluates (characteristicReal A) m v := by
  classical
  simp only [firstUndefinedSearch, Nat.mem_rfind, Part.mem_some_iff,
    Bool.true_eq, Bool.false_eq, Bool.not_eq_true_eq_eq_false, Bool.not_eq_false_eq_eq_true]
  have hz (m : Nat) : definedTest A (f,m) = false ↔
      ∀ v, ¬ (FiniteFunctional.functionalOfNat f).Evaluates (characteristicReal A) m v := by
    rw [← Bool.not_eq_true, definedTest_eq_true_iff]
    simp only [not_exists]
  simp only [hz, definedTest_eq_true_iff]

/-- Finiteness proves termination of this actual search on every input code. -/
theorem firstUndefinedSearch_total (A : Set Nat) (f : Nat) :
    (firstUndefinedSearch A f).Dom := by
  obtain ⟨n, hn⟩ := (FiniteFunctional.functionalOfNat f).exists_first_undefined
    (characteristicReal A)
  exact Part.dom_iff_mem.mpr ⟨n, (mem_firstUndefinedSearch_iff A f n).mpr hn⟩

/-- The verifier reads `A` and the actual tuple oracle, and checks a supplied
lower bound on use length. -/
noncomputable def separatingPrefixTest (A : Set Nat) (L : List Real)
    (p : Nat × Nat) : Bool :=
  decide (p.1 ≤ ((decodeList (α := Bool)) p.2).length) &&
    initialSegmentTest A ((decodeList (α := Bool)) p.2) &&
    protectedUseTest L ((decodeList (α := Bool)) p.2)

theorem computableIn_separatingPrefixTest (A : Set Nat) (L : List Real) :
    ComputableIn {oracle (setJoin A (tupleOracle L))} (separatingPrefixTest A L) := by
  have hd : Primrec (fun p : Nat × Nat => (decodeList (α := Bool)) p.2) := (primrec_decodeList (α := Bool)).comp Primrec.snd
  have hb : Primrec (fun p : Nat × Nat => decide (p.1 ≤ ((decodeList (α := Bool)) p.2).length)) :=
    (Primrec.nat_le.comp .fst (Primrec.list_length.comp hd)).decide
  have ha := computableIn_comp_general
    (computableIn_initialSegment A (Functional.computableIn_characteristicReal A
      (setReducible_setJoin_left A (tupleOracle L)))) hd.computableIn
  have hl := computableIn_comp_general
    (computableIn_of_setReducible (setReducible_setJoin_right A (tupleOracle L))
      (computableIn_protectedUseTest L)) hd.computableIn
  unfold separatingPrefixTest
  exact computableIn_comp_general Primrec.and.computableIn
    (computableIn_pair_general
      (computableIn_comp_general Primrec.and.computableIn
        (computableIn_pair_general hb.computableIn ha)) hl)

@[simp] theorem separatingPrefixTest_eq_true_iff (A : Set Nat) (L : List Real)
    (b c : Nat) : separatingPrefixTest A L (b,c) = true ↔
      b ≤ ((decodeList (α := Bool)) c).length ∧
      InitialSegment ((decodeList (α := Bool)) c) (characteristicReal A) ∧
      ∀ X ∈ L, ¬ InitialSegment ((decodeList (α := Bool)) c) X := by
  simp [separatingPrefixTest, and_assoc]

/-- Search literal finite-string codes. Every step is a total finite oracle test. -/
noncomputable def separatingPrefixSearch (A : Set Nat) (L : List Real)
    (bound : Nat) : Part Nat :=
  Nat.rfind (fun c => Part.some (separatingPrefixTest A L (bound,c)))

theorem recursiveIn_separatingPrefixSearch (A : Set Nat) (L : List Real) :
    RecursiveIn {oracle (setJoin A (tupleOracle L))} (separatingPrefixSearch A L) :=
  recursiveIn_rfind_general (computableIn_separatingPrefixTest A L)

/-- Every returned code literally decodes to a sufficiently long separating
prefix of the actual characteristic real. -/
theorem separatingPrefixSearch_spec (A : Set Nat) (L : List Real) (bound c : Nat)
    (hc : c ∈ separatingPrefixSearch A L bound) :
    bound ≤ ((decodeList (α := Bool)) c).length ∧
      InitialSegment ((decodeList (α := Bool)) c) (characteristicReal A) ∧
      ∀ X ∈ L, ¬ InitialSegment ((decodeList (α := Bool)) c) X := by
  apply (separatingPrefixTest_eq_true_iff A L bound c).mp
  exact (Part.mem_some_iff.mp (Nat.rfind_spec hc)).symm

/-- Termination is exactly the intended unprotected-real hypothesis. -/
theorem separatingPrefixSearch_dom_iff (A : Set Nat) (L : List Real) (bound : Nat) :
    (separatingPrefixSearch A L bound).Dom ↔ ∀ X ∈ L, characteristicReal A ≠ X := by
  constructor
  · intro h X hX he
    obtain ⟨c,hc⟩ := Part.dom_iff_mem.mp h
    obtain ⟨_, hp, hs⟩ := separatingPrefixSearch_spec A L bound c hc
    exact hs X hX (he ▸ hp)
  · intro h
    obtain ⟨k,hk,hs⟩ := exists_separating_prefix (characteristicReal A) L h bound
    apply Nat.rfind_dom.mpr
    refine ⟨Encodable.encode (realPrefix (characteristicReal A) k), ?_, ?_⟩
    · apply Part.mem_some_iff.mpr
      symm
      apply (separatingPrefixTest_eq_true_iff A L bound _).mpr
      simpa [decodeList] using And.intro hk
        (And.intro (realPrefix_initialSegment (characteristicReal A) k) hs)
    · intro m hm
      trivial

/-- A computable strict bound on every old use; no choice of a finite maximum. -/
def oldUseBound (f : Nat) : Nat :=
  (FiniteFunctional.enumerationList f).foldr (fun a b => a.use.length + b) 0 + 1

theorem primrec_oldUseBound : Primrec oldUseBound := by
  have hs : Primrec (fun p : Nat × (Axiom × Nat) => p.2.1.use.length + p.2.2) :=
    Primrec.nat_add.comp
      (Primrec.list_length.comp (Axiom.primrec_use.comp (Primrec.fst.comp .snd)))
      (Primrec.snd.comp .snd)
  exact Primrec.succ.comp (Primrec.list_foldr
    FiniteFunctional.primrec_enumerationList (.const 0) hs.to₂)

theorem use_lt_oldUseBound (f : Nat) (a : Axiom)
    (ha : a ∈ (FiniteFunctional.functionalOfNat f).axioms) :
    a.use.length < oldUseBound f := by
  have hm : a ∈ FiniteFunctional.enumerationList f := by simpa using ha
  have hsum : ∀ (l : List Axiom), a ∈ l →
      a.use.length ≤ l.foldr (fun a b => a.use.length + b) 0 := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih =>
      intro h
      rcases List.mem_cons.mp h with rfl | h
      · simp
      · have := ih h
        simp only [List.foldr_cons]
        omega
  have := hsum _ hm
  unfold oldUseBound
  omega

/-- Literal output list: the old effective list with the requested axiom appended. -/
def appendedCode (p : (Nat × Bool) × (Nat × Nat)) : Nat :=
  Encodable.encode (FiniteFunctional.enumerationList p.1.1 ++
    [(⟨p.2.1,p.1.2,(decodeList (α := Bool)) p.2.2⟩ : Axiom)])

private theorem primrec_appendedCode : Primrec appendedCode := by
  have ha : Primrec (fun p : (Nat × Bool) × (Nat × Nat) =>
      (p.2.1,p.1.2,(decodeList (α := Bool)) p.2.2)) :=
    (Primrec.fst.comp .snd).pair ((Primrec.snd.comp .fst).pair
      ((primrec_decodeList (α := Bool)).comp (Primrec.snd.comp .snd)))
  have hax : Primrec (fun p : (Nat × Bool) × (Nat × Nat) =>
      (⟨p.2.1,p.1.2,(decodeList (α := Bool)) p.2.2⟩ : Axiom)) := Primrec.of_equiv_symm.comp ha
  exact Primrec.encode.comp (Primrec.list_append.comp
    (FiniteFunctional.primrec_enumerationList.comp (Primrec.fst.comp .fst))
    (Primrec.list_cons.comp hax (.const [])))

/-- The actual coding algorithm, partial precisely at the separating-prefix
search. It never chooses an existential extension. -/
noncomputable def extend (A : Set Nat) (L : List Real) (p : Nat × Bool) : Part Nat :=
  (firstUndefinedSearch A p.1).bind fun n =>
    (separatingPrefixSearch A L (oldUseBound p.1)).map fun c => appendedCode (p,(n,c))

theorem recursiveIn_extend (A : Set Nat) (L : List Real) :
    RecursiveIn {oracle (setJoin A (tupleOracle L))} (extend A L) := by
  have hn : RecursiveIn {oracle (setJoin A (tupleOracle L))}
      (fun p : Nat × Bool => firstUndefinedSearch A p.1) :=
    recursiveIn_comp (recursiveIn_firstUndefinedSearch_join A L)
    Primrec.fst.computableIn
  have hp : RecursiveIn {oracle (setJoin A (tupleOracle L))}
      (fun q : (Nat × Bool) × Nat =>
        separatingPrefixSearch A L (oldUseBound q.1.1)) :=
    recursiveIn_comp (recursiveIn_separatingPrefixSearch A L)
      (primrec_oldUseBound.comp (Primrec.fst.comp Primrec.fst)).computableIn
  have hout : Primrec (fun q : ((Nat × Bool) × Nat) × Nat =>
      appendedCode (q.1.1,(q.1.2,q.2))) :=
    primrec_appendedCode.comp ((Primrec.fst.comp .fst).pair
      ((Primrec.snd.comp .fst).pair .snd))
  exact recursiveIn_bind hn (recursiveIn_map hp hout.computableIn)

theorem extend_total (A : Set Nat) (L : List Real)
    (hA : ∀ X ∈ L, characteristicReal A ≠ X) (p : Nat × Bool) :
    (extend A L p).Dom := by
  obtain ⟨n,hn⟩ := Part.dom_iff_mem.mp (firstUndefinedSearch_total A p.1)
  obtain ⟨c,hc⟩ := Part.dom_iff_mem.mp
    ((separatingPrefixSearch_dom_iff A L (oldUseBound p.1)).mpr hA)
  exact Part.dom_iff_mem.mpr ⟨_, Part.mem_bind hn (Part.mem_map _ hc)⟩

private theorem initialSegment_eq_realPrefix {σ : BinaryString} {X : Real}
    (h : InitialSegment σ X) : σ = realPrefix X σ.length := by
  apply List.ext_getElem (by simp)
  intro i hi hk
  simpa [realPrefix] using h i hi

/-- Every actual result decodes to the intended one-axiom forcing extension.
Old computations on every real remain applicable with the same output. -/
theorem extend_spec (A : Set Nat) (L : List Real) (p : Nat × Bool) (q : Nat)
    (hq : q ∈ extend A L p) :
    ∃ n σ,
      (∀ v, ¬ (FiniteFunctional.functionalOfNat p.1).Evaluates (characteristicReal A) n v) ∧
      (⟨FiniteFunctional.functionalOfNat q,L⟩ : Condition) ≤
        ⟨FiniteFunctional.functionalOfNat p.1,L⟩ ∧
      (FiniteFunctional.functionalOfNat q).Evaluates (characteristicReal A) n p.2 ∧
      q = Encodable.encode (FiniteFunctional.enumerationList p.1 ++ [(⟨n,p.2,σ⟩ : Axiom)]) ∧
      (∀ X m v, (FiniteFunctional.functionalOfNat p.1).Evaluates X m v →
        (FiniteFunctional.functionalOfNat q).Evaluates X m v) := by
  obtain ⟨n,hn,hout⟩ := Part.mem_bind_iff.mp hq
  obtain ⟨c,hc,hcode⟩ := (Part.mem_map_iff _).mp hout
  obtain ⟨hundef,hprev⟩ := (mem_firstUndefinedSearch_iff A p.1 n).mp hn
  obtain ⟨hbound,hprefix,havoid⟩ :=
    separatingPrefixSearch_spec A L (oldUseBound p.1) c hc
  let σ := (decodeList (α := Bool)) c
  have heq : σ = realPrefix (characteristicReal A) σ.length :=
    initialSegment_eq_realPrefix hprefix
  have hlong : ∀ a ∈ (FiniteFunctional.functionalOfNat p.1).axioms,
      a.use.length < σ.length := by
    intro a ha
    exact lt_of_lt_of_le (use_lt_oldUseBound p.1 a ha) hbound
  let G := (FiniteFunctional.functionalOfNat p.1).insertAlong (characteristicReal A)
    n p.2 σ.length hundef hprev hlong
  have hG : G.axioms = (FiniteFunctional.enumerationList p.1 ++
      [(⟨n,p.2,σ⟩ : Axiom)]).toFinset := by
    simp [G, FiniteFunctional.insertAlong, ← heq, FiniteFunctional.functionalOfNat_axioms]
  have hv : FiniteFunctional.ValidList (FiniteFunctional.enumerationList p.1 ++
      [(⟨n,p.2,σ⟩ : Axiom)]) := by
    rw [FiniteFunctional.validList_iff, ← hG]
    exact ⟨G.consistent,G.use_mono,G.downward⟩
  have hdecode : FiniteFunctional.functionalOfNat q = G := by
    have hqc : q = Encodable.encode (FiniteFunctional.enumerationList p.1 ++
        [(⟨n,p.2,σ⟩ : Axiom)]) := hcode.symm
    rw [hqc, FiniteFunctional.functionalOfNat_encode _ hv]
    have haxioms : (FiniteFunctional.ofList _ hv).axioms = G.axioms := hG.symm
    have ext : ∀ (F G : FiniteFunctional), F.axioms = G.axioms → F = G := by
      rintro ⟨fa,fc,fm,fd⟩ ⟨ga,gc,gm,gd⟩ h
      cases h
      rfl
    exact ext _ _ haxioms
  have hext : (⟨G,L⟩ : Condition) ≤ ⟨FiniteFunctional.functionalOfNat p.1,L⟩ := by
    constructor
    · exact Finset.subset_insert _ _
    · intro a ha hna b hb
      have ha' : a = ⟨n,p.2,realPrefix (characteristicReal A) σ.length⟩ :=
        (Finset.mem_insert.mp ha).resolve_right hna
      subst a
      simpa using hlong b hb
    · exact fun _ h => h
    · intro a ha hna X hX
      have ha' : a = ⟨n,p.2,realPrefix (characteristicReal A) σ.length⟩ :=
        (Finset.mem_insert.mp ha).resolve_right hna
      subst a
      simpa only [← heq] using havoid X hX
  refine ⟨n,σ,hundef,?_,?_,hcode.symm,?_⟩
  · simpa only [hdecode] using hext
  · rw [hdecode]
    exact ⟨_, Finset.mem_insert_self _ _,rfl,rfl,
      realPrefix_initialSegment (characteristicReal A) σ.length⟩
  · intro X m v hv
    rw [hdecode]
    exact FiniteFunctional.evaluates_mono hext.inclusion hv

/-- At every previously applicable input, consistency excludes any changed
output, for all reals (not just the coding real). -/
theorem extend_preserves_output (A : Set Nat) (L : List Real) (p : Nat × Bool) (q : Nat)
    (hq : q ∈ extend A L p) (X : Real) (m : Nat) (v : Bool)
    (hv : (FiniteFunctional.functionalOfNat p.1).Evaluates X m v) (w : Bool) :
    (FiniteFunctional.functionalOfNat q).Evaluates X m w ↔ w = v := by
  obtain ⟨_,_,_,_,_,_,hpres⟩ := extend_spec A L p q hq
  have hv' := hpres X m v hv
  constructor
  · intro hw
    exact FiniteFunctional.evaluates_unique hw hv'
  · rintro rfl
    exact hv'

end TuringJump.Forcing.CodingExtension
