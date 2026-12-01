module

public import TuringJump.Models.ZF.SetClosure
public import TuringJump.Models.Membership.ChoiceSemantics

/-! Literal Replacement in actual transitive ZF models. These lemmas do not
assume Choice or an enumeration of the model. Oracle convergence definability
is a separate obligation; the image lemmas do not supply that obligation. -/

@[expose] public section
namespace TuringJump.Models.ZFOracleClosure
open FirstOrder FirstOrder.Language



/-- The exact finite Replacement schema, on the actual membership structure.
Only the original schema part of ZF is used. -/
theorem replacement {N : ZFSet}
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) {n : ℕ}
    (phi : membershipLanguage.Formula (Fin (n+1) ⊕ Fin 2))
    (w : Fin (n+1) → membershipSetStructure N)
    (ht : ∀ x : membershipSetStructure N, x.val.value ∈ (w 0).val.value →
      ∃! y : membershipSetStructure N, phi.Realize (Sum.elim w ![x,y])) :
    ∃ a : membershipSetStructure N, ∀ y : membershipSetStructure N,
      y.val.value ∈ a.val.value ↔ ∃ x : membershipSetStructure N,
        x.val.value ∈ (w 0).val.value ∧ phi.Realize (Sum.elim w ![x,y]) := by
  have hs := ((model_membershipZFTheory_iff _).mp hZF).1
  rw [Theory.model_iff] at hs
  have hh := hs _ (show membershipSchemaSentence (.replacement n phi) ∈
    membershipSchemaTheory from ⟨.replacement n phi,rfl⟩)
  simp only [membershipSchemaSentence,Sentence.Realize,Formula.realize_iAlls,
    Formula.realize_relabel] at hh
  have hr : (replacementFormula phi 0).Realize w := hh w
  simp only [replacementFormula,Formula.realize_imp,Formula.realize_iAlls,
    Formula.realize_iExsUnique,Formula.realize_iExs,Formula.realize_inf,
    Formula.realize_iff,realize_binaryInstance_model,Function.comp_def,Sum.elim_inl,Sum.elim_inr] at hr
  change (∀ x : Unit → membershipSetStructure N,
    (x ()).val.value ∈ (w 0).val.value → ∃! y : Unit → membershipSetStructure N,
      phi.Realize (Sum.elim w ![x (),y ()])) →
    (∃ a : Unit → membershipSetStructure N, ∀ y : Unit → membershipSetStructure N,
      (y ()).val.value ∈ (a ()).val.value ↔ ∃ x : Unit → membershipSetStructure N,
        (x ()).val.value ∈ (w 0).val.value ∧
          phi.Realize (Sum.elim w ![x (),y ()])) at hr
  obtain ⟨a,ha⟩ := hr (fun x hx => ((Equiv.funUnique Unit _).existsUnique_congr_right).mpr (ht (x ()) hx))
  refine ⟨a (),fun y => ?_⟩
  constructor
  · intro hy
    obtain ⟨x,hx,hp⟩ := (ha (fun _ => y)).mp hy
    exact ⟨x (),hx,hp⟩
  · rintro ⟨x,hx,hp⟩
    exact (ha (fun _ => y)).mpr ⟨fun _ => x,hx,hp⟩

/-- A literal internally total definition constructs the same external image.
The exactness premise must be proved for the supplied literal formula; it is
not an arithmetic-closure class or an assumption that the image belongs to N. -/
theorem image_mem {N : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) {n : ℕ}
    (phi : membershipLanguage.Formula (Fin (n+1) ⊕ Fin 2))
    (w : Fin (n+1) → membershipSetStructure N) (F : ZFSet → ZFSet)
    (ht : ∀ x : membershipSetStructure N, x.val.value ∈ (w 0).val.value →
      ∃! y : membershipSetStructure N, phi.Realize (Sum.elim w ![x,y]))
    (he : ∀ x y : membershipSetStructure N, x.val.value ∈ (w 0).val.value →
      (phi.Realize (Sum.elim w ![x,y]) ↔ y.val.value = F x.val.value)) :
    letI : ZFSet.Definable₁ F := Classical.allZFSetDefinable _
    ZFSet.image F (w 0).val.value ∈ N := by
  classical
  let _ : ZFSet.Definable₁ F := Classical.allZFSetDefinable _
  obtain ⟨a,ha⟩ := replacement hZF phi w ht
  have hEq : a.val.value = ZFSet.image F (w 0).val.value := by
    apply ZFSet.ext
    intro y
    rw [ZFSet.mem_image]
    constructor
    · intro hy
      let ym : membershipSetStructure N := ⟨⟨y⟩,hN _ a.property hy⟩
      obtain ⟨x,hx,hp⟩ := (ha ym).mp hy
      exact ⟨x.val.value,hx,((he x ym hx).mp hp).symm⟩
    · rintro ⟨x,hx,hxy⟩
      let xm : membershipSetStructure N := ⟨⟨x⟩,hN _ (w 0).property hx⟩
      obtain ⟨ym,hp,_⟩ := ht xm hx
      have hy : ym.val.value = y := ((he xm ym hx).mp hp).trans hxy
      have hm := (ha ym).mpr ⟨xm,hx,hp⟩
      rwa [hy] at hm
  exact hEq ▸ a.property

/-- The canonical exact graph of a family of actual reals. -/
noncomputable def familyGraph (U : ℕ → Set ℕ) : ZFSet :=
  ZFSet.range (fun n : ℕ => ZFSet.pair (finiteOrdinal n).value (realSet (U n)))

@[simp] theorem mem_familyGraph (U : ℕ → Set ℕ) (p : ZFSet) :
    p ∈ familyGraph U ↔ ∃ n, ZFSet.pair (finiteOrdinal n).value (realSet (U n)) = p := by
  exact ZFSet.mem_range

/-- At every index the graph has exactly the original real as its value. -/
@[simp] theorem pair_mem_familyGraph_iff (U : ℕ → Set ℕ) (n : ℕ) (r : ZFSet) :
    ZFSet.pair (finiteOrdinal n).value r ∈ familyGraph U ↔ r = realSet (U n) := by
  rw [mem_familyGraph]
  constructor
  · rintro ⟨m,hm⟩
    obtain ⟨hmn,hr⟩ := ZFSet.pair_inj.mp hm
    have hmn' : m = n := finiteOrdinal_injective (SetUniverse.ext hmn)
    simpa only [hmn'] using hr.symm
  · intro hr
    exact ⟨n,by rw [hr]⟩

/-- Replacement produces one exact external range from a single literal
formula. Totality is internal; no pointwise-to-uniform inference occurs. -/
theorem range_mem {N : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) {n : ℕ}
    (phi : membershipLanguage.Formula (Fin (n+1) ⊕ Fin 2))
    (w : Fin (n+1) → membershipSetStructure N) (hw : (w 0).val.value = omega.value)
    (F : ℕ → ZFSet)
    (ht : ∀ x : membershipSetStructure N, x.val.value ∈ omega.value →
      ∃! y : membershipSetStructure N, phi.Realize (Sum.elim w ![x,y]))
    (he : ∀ k (x y : membershipSetStructure N), x.val.value = (finiteOrdinal k).value →
      (phi.Realize (Sum.elim w ![x,y]) ↔ y.val.value = F k)) :
    ZFSet.range F ∈ N := by
  obtain ⟨a,ha⟩ := replacement hZF phi w (fun x hx => ht x (hw ▸ hx))
  have heq : a.val.value = ZFSet.range F := by
    apply ZFSet.ext
    intro y
    rw [ZFSet.mem_range]
    constructor
    · intro hy
      let ym : membershipSetStructure N := ⟨⟨y⟩,hN _ a.property hy⟩
      obtain ⟨x,hx,hp⟩ := (ha ym).mp hy
      obtain ⟨k,hk⟩ := (mem_omega_iff x.val).mp (hw ▸ hx)
      exact ⟨k,((he k x ym (congrArg SetUniverse.value hk).symm).mp hp).symm⟩
    · rintro ⟨k,rfl⟩
      have hkN := hN _ (w 0).property (hw ▸ finiteOrdinal_mem_omega k)
      let x : membershipSetStructure N := ⟨finiteOrdinal k,hkN⟩
      obtain ⟨ym,hp,_⟩ := ht x (finiteOrdinal_mem_omega k)
      have heym := (he k x ym rfl).mp hp
      have hm := (ha ym).mpr ⟨x,hw ▸ finiteOrdinal_mem_omega k,hp⟩
      rwa [heym] at hm
  exact heq ▸ a.property

/-- One literal extensional definition of each slice of a binary predicate.
The two distinguished slots are the index and the output set. -/
noncomputable def sliceRelation {α : Type}
    (bits : membershipLanguage.Formula (α ⊕ Fin 2)) (ω : α) :
    membershipLanguage.Formula (α ⊕ Fin 2) :=
  ((memFormula (Sum.inr ()) (Sum.inl (Sum.inr 1))).iff
    (memFormula (Sum.inr ()) (Sum.inl (Sum.inl ω)) ⊓
      bits.relabel (Sum.elim (Sum.inl ∘ Sum.inl)
        ![Sum.inl (Sum.inr 0),Sum.inr ()]))).iAlls Unit

theorem sliceRelation_realize {N : ZFSet} {α : Type}
    (bits : membershipLanguage.Formula (α ⊕ Fin 2)) (ω : α)
    (w : α → membershipSetStructure N) (x y : membershipSetStructure N) :
    (sliceRelation bits ω).Realize (Sum.elim w ![x,y]) ↔
      ∀ k : membershipSetStructure N, k.val.value ∈ y.val.value ↔
        k.val.value ∈ (w ω).val.value ∧ bits.Realize (Sum.elim w ![x,k]) := by
  simp only [sliceRelation,Formula.realize_iAlls,Formula.realize_iff,
    Formula.realize_inf,Formula.realize_relabel]
  have hv (k : Unit → membershipSetStructure N) :
      Sum.elim (Sum.elim w ![x,y]) k ∘
        Sum.elim (Sum.inl ∘ Sum.inl) ![Sum.inl (Sum.inr 0),Sum.inr ()] =
      Sum.elim w ![x,k ()] := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => fin_cases i <;> rfl
  simp only [hv]
  change (∀ k : Unit → membershipSetStructure N,
    (k ()).val.value ∈ y.val.value ↔ (k ()).val.value ∈ (w ω).val.value ∧
      bits.Realize (Sum.elim w ![x,k ()])) ↔ _
  exact ⟨fun h k => h (fun _ => k),fun h k => h (k ())⟩

/-- Separation supplies each slice, and transitivity proves its uniqueness.
The predicate is one fixed finite formula, uniform in the index. -/
theorem existsUnique_slice {N : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) {n : ℕ}
    (bits : membershipLanguage.Formula (Fin (n+1) ⊕ Fin 2))
    (w : Fin (n+1) → membershipSetStructure N) (x : membershipSetStructure N) :
    ∃! y : membershipSetStructure N,
      (sliceRelation bits 0).Realize (Sum.elim w ![x,y]) := by
  let w' : Fin (n+2) → membershipSetStructure N := Fin.lastCases x w
  let r : Fin (n+1) ⊕ Fin 2 → Fin (n+2) ⊕ Unit :=
    Sum.elim (fun i => Sum.inl i.castSucc)
      ![Sum.inl (Fin.last (n+1)),Sum.inr ()]
  obtain ⟨y,hy⟩ := ZFSetClosure.separation hZF (bits.relabel r) w'
  have hr (k : membershipSetStructure N) :
      Sum.elim w' (fun _ : Unit => k) ∘ r = Sum.elim w ![x,k] := by
    funext i
    cases i with
    | inl i => simp [r,w']
    | inr i => fin_cases i <;> simp [r,w']
  have hy' : (sliceRelation bits 0).Realize (Sum.elim w ![x,y]) := by
    rw [sliceRelation_realize]
    intro k
    have hk := hy k
    have hw0 : w' 0 = w 0 := Fin.lastCases_castSucc (0 : Fin (n+1))
    simpa only [Formula.realize_relabel,hr,hw0] using hk
  refine ⟨y,hy',fun z hz => ?_⟩
  rw [sliceRelation_realize] at hy' hz
  apply Subtype.ext
  apply SetUniverse.ext
  apply ZFSet.ext
  intro k
  constructor
  · intro hk
    let km : membershipSetStructure N := ⟨⟨k⟩,hN _ z.property hk⟩
    exact (hy' km).mpr ((hz km).mp hk)
  · intro hk
    let km : membershipSetStructure N := ⟨⟨k⟩,hN _ y.property hk⟩
    exact (hz km).mpr ((hy' km).mp hk)

/-- Exactness of the slice, using only the numerical meaning of the one bit
formula. In particular the external real need not be assumed to belong to N. -/
theorem sliceRelation_iff_realSet {N : ZFSet} (hN : N.IsTransitive) {n : ℕ}
    (bits : membershipLanguage.Formula (Fin (n+1) ⊕ Fin 2))
    (w : Fin (n+1) → membershipSetStructure N) (hw : (w 0).val.value = omega.value)
    (x : membershipSetStructure N) (X : Set ℕ)
    (hb : ∀ k (v : membershipSetStructure N), v.val.value = (finiteOrdinal k).value →
      (bits.Realize (Sum.elim w ![x,v]) ↔ k ∈ X))
    (y : membershipSetStructure N) :
    (sliceRelation bits 0).Realize (Sum.elim w ![x,y]) ↔ y.val.value = realSet X := by
  rw [sliceRelation_realize]
  constructor
  · intro hy
    apply ZFSet.ext
    intro k
    constructor
    · intro hk
      let km : membershipSetStructure N := ⟨⟨k⟩,hN _ y.property hk⟩
      obtain ⟨hkw,hbit⟩ := (hy km).mp hk
      obtain ⟨i,hi⟩ := (mem_omega_iff km.val).mp (hw ▸ hkw)
      have hi' := congrArg SetUniverse.value hi
      change (finiteOrdinal i).value = k at hi'
      rw [← hi']
      exact (finiteOrdinal_mem_realSet X i).mpr ((hb i km hi'.symm).mp hbit)
    · intro hk
      have hkw := realSet_subset_omega X hk
      have hkmN := hN _ (w 0).property (hw ▸ hkw)
      let km : membershipSetStructure N := ⟨⟨k⟩,hkmN⟩
      obtain ⟨i,hi⟩ := (mem_omega_iff km.val).mp hkw
      have hi' := congrArg SetUniverse.value hi
      have hix : i ∈ X := (finiteOrdinal_mem_realSet X i).mp (hi' ▸ hk)
      exact (hy km).mpr ⟨hw ▸ hkw,(hb i km hi'.symm).mpr hix⟩
  · intro hy k
    rw [hy,hw]
    constructor
    · intro hk
      have hkw := realSet_subset_omega X hk
      obtain ⟨i,hi⟩ := (mem_omega_iff k.val).mp hkw
      have hi' := congrArg SetUniverse.value hi
      exact ⟨hkw,(hb i k hi'.symm).mpr
        ((finiteOrdinal_mem_realSet X i).mp (hi' ▸ hk))⟩
    · rintro ⟨hkw,hbit⟩
      obtain ⟨i,hi⟩ := (mem_omega_iff k.val).mp hkw
      have hi' := congrArg SetUniverse.value hi
      rw [← hi']
      exact (finiteOrdinal_mem_realSet X i).mpr ((hb i k hi'.symm).mp hbit)

/-- A numerically correct literal bit formula constructs the same external
real by Separation. No membership assumption on that real is needed. -/
theorem realSet_mem_of_bitFormula {N : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) {n : ℕ}
    (bits : membershipLanguage.Formula (Fin (n+1) ⊕ Fin 2))
    (w : Fin (n+1) → membershipSetStructure N) (hw : (w 0).val.value = omega.value)
    (x : membershipSetStructure N) (X : Set ℕ)
    (hb : ∀ k (v : membershipSetStructure N), v.val.value = (finiteOrdinal k).value →
      (bits.Realize (Sum.elim w ![x,v]) ↔ k ∈ X)) : realSet X ∈ N := by
  obtain ⟨y,hy,_⟩ := existsUnique_slice hN hZF bits w x
  have he := (sliceRelation_iff_realSet hN bits w hw x X hb y).mp hy
  exact he ▸ y.property


/-- One formula for the pair of an index and its entire slice. -/
noncomputable def slicePairRelation {α : Type}
    (bits : membershipLanguage.Formula (α ⊕ Fin 2)) (ω : α) :
    membershipLanguage.Formula (α ⊕ Fin 2) :=
  (((sliceRelation bits ω).relabel (Sum.elim (Sum.inl ∘ Sum.inl)
      ![Sum.inl (Sum.inr 0),Sum.inr ()])) ⊓
    pairObjectFormula (Sum.inl (Sum.inr 0)) (Sum.inr ())
      (Sum.inl (Sum.inr 1))).iExs Unit

theorem slicePairRelation_realize {N : ZFSet} (hN : N.IsTransitive) {α : Type}
    (bits : membershipLanguage.Formula (α ⊕ Fin 2)) (ω : α)
    (w : α → membershipSetStructure N) (x y : membershipSetStructure N) :
    (slicePairRelation bits ω).Realize (Sum.elim w ![x,y]) ↔
      ∃ r : membershipSetStructure N,
        (sliceRelation bits ω).Realize (Sum.elim w ![x,r]) ∧
          y.val.value = ZFSet.pair x.val.value r.val.value := by
  simp only [slicePairRelation,Formula.realize_iExs,Formula.realize_inf,
    Formula.realize_relabel,pairObjectFormula_model hN]
  have hv (r : Unit → membershipSetStructure N) :
      Sum.elim (Sum.elim w ![x,y]) r ∘
        Sum.elim (Sum.inl ∘ Sum.inl) ![Sum.inl (Sum.inr 0),Sum.inr ()] =
      Sum.elim w ![x,r ()] := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => fin_cases i <;> rfl
  simp only [hv]
  exact ⟨fun ⟨r,hr,hp⟩ => ⟨r (),hr,hp⟩,fun ⟨r,hr,hp⟩ => ⟨fun _ => r,hr,hp⟩⟩

/-- Pairing and Separation give internal unique totality, before Replacement.
No totality or internal-family hypothesis is supplied by the caller. -/
theorem existsUnique_slicePair {N : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) {n : ℕ}
    (bits : membershipLanguage.Formula (Fin (n+1) ⊕ Fin 2))
    (w : Fin (n+1) → membershipSetStructure N) (x : membershipSetStructure N) :
    ∃! y : membershipSetStructure N,
      (slicePairRelation bits 0).Realize (Sum.elim w ![x,y]) := by
  obtain ⟨r,hr,hu⟩ := existsUnique_slice hN hZF bits w x
  let y : membershipSetStructure N :=
    ⟨⟨ZFSet.pair x.val.value r.val.value⟩,ZFSetClosure.pair_mem hN hZF x.property r.property⟩
  refine ⟨y,(slicePairRelation_realize hN bits 0 w x y).mpr ⟨r,hr,rfl⟩,?_⟩
  intro z hz
  obtain ⟨r',hr',hp⟩ := (slicePairRelation_realize hN bits 0 w x z).mp hz
  have he := hu r' hr'
  apply Subtype.ext
  apply SetUniverse.ext
  simpa only [he] using hp

/-- A single binary bit formula constructs the entire exact family graph.
This derives internal slices and pairs and then uses literal Replacement.
The only unproved application obligation is the displayed numerical semantics
of `bits`; no membership, slice totality or graph closure is assumed. -/
theorem familyGraph_mem_of_bitFormula {N : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) {n : ℕ}
    (bits : membershipLanguage.Formula (Fin (n+1) ⊕ Fin 2))
    (w : Fin (n+1) → membershipSetStructure N) (hw : (w 0).val.value = omega.value)
    (U : ℕ → Set ℕ)
    (hb : ∀ i k (x v : membershipSetStructure N),
      x.val.value = (finiteOrdinal i).value → v.val.value = (finiteOrdinal k).value →
      (bits.Realize (Sum.elim w ![x,v]) ↔ k ∈ U i)) :
    familyGraph U ∈ N := by
  apply range_mem hN hZF (slicePairRelation bits 0) w hw
      (fun i => ZFSet.pair (finiteOrdinal i).value (realSet (U i)))
  · intro x _
    exact existsUnique_slicePair hN hZF bits w x
  · intro i x y hx
    rw [slicePairRelation_realize hN]
    have hs := sliceRelation_iff_realSet hN bits w hw x (U i)
      (fun k v hv => hb i k x v hx hv)
    constructor
    · rintro ⟨r,hr,hp⟩
      rw [(hs r).mp hr,hx] at hp
      exact hp
    · intro hy
      obtain ⟨r,hr,_⟩ := existsUnique_slice hN hZF bits w x
      exact ⟨r,hr,by rw [hx,(hs r).mp hr]; exact hy⟩


end TuringJump.Models.ZFOracleClosure
