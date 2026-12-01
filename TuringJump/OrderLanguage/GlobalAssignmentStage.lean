module

public import TuringJump.OrderLanguage.GlobalAssignmentRealization
public import TuringJump.OrderLanguage.CanonicalAssignmentExtension
public import TuringJump.Models.Elementary.NativeIdeal

/-! Original-model certificates and actual stages for a given global map. No global extension or
generic-input representation is constructed here. -/

@[expose] public section
namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language Models Coding Coding.MembershipSyntax

/-- An external certificate identifying the original native graph followed by pi.
Actual code constructions discharge this certificate; it is not a substitute
for the finite pure-order assignment type. -/
def GlobalAssignmentData (pi : ClassicalDegree ≃o ClassicalDegree)
    (d : RelationCode 1) (E : ℕ ≃ DecodedDomain d)
    (R F : RelationCode 2) (I : RelationCode 1) (G : RelationCode 2) : Prop :=
  let relation := fun i j => decodedBinary R (E i).val (E j).val
  let := natMembershipStructure relation
  ∃ ω z f, StandardOmegaWitness relation ω z f ∧
    (∀ x y, (∀ u, relation u x ↔ relation u y) → x = y) ∧
    (∀ n u, decodedBinary F (E n).val (E u).val ↔ f n = u) ∧
    (∀ y, decodedUnary I y ↔ y ∈ pi '' AbstractDegree.degreeImage relation ω f) ∧
    ∀ x y, decodedBinary G x y ↔ nativeAssignmentGraph relation ω f d E x (pi.symm y)

/-- Actual certificates and finite typed assignments for the given global map are constructed for
every original countable family. Their range contains its entire pi-image; the external
certificate is not assumed. -/
theorem exists_globalTypedAssignment
    (pi : ClassicalDegree ≃o ClassicalDegree)
    (d : RelationCode 1) (s : RelationCode 2) (a m : RelationCode 3)
    (z : ClassicalDegree) (E : ℕ ≃ DecodedDomain d)
    (hz : (E 0).val = z)
    (hs : ∀ i j, decodedBinary s (E i).val (E j).val ↔ j = i+1)
    (ha : ∀ i j k, decodedTernary a (E i).val (E j).val (E k).val ↔ k = i+j)
    (hm : ∀ i j k, decodedTernary m (E i).val (E j).val (E k).val ↔ k = i*j)
    (D : Set ClassicalDegree) (hD : D.Countable) :
    ∃ R S F : RelationCode 2, ∃ V I : RelationCode 1, ∃ G : RelationCode 2,
      GlobalAssignmentData pi d E R F I G ∧
      (typedAssignmentFormula d s a m z R S F V I G).Realize id ∧
      ∀ x ∈ D, decodedUnary I (pi x) := by
  obtain ⟨N,_,hn,hw,e,ht,hstd,hnum,hD',_⟩ := exists_enumerated_nativeIdeal_model D hD
  let relation := natRelation e
  let := natMembershipStructure relation
  have hR : ∀ b : Fin 2 → ℕ, Structure.RelMap (L := membershipLanguage) orderRel.le b ↔
      relation (b 0) (b 1) := fun _ => Iff.rfl
  have hb := ht
  rw [Theory.model_iff] at hb
  have he := AbstractMembershipPairs.extensionality_of_sentence hR
    (hb _ (Or.inr ⟨.extensionality,rfl⟩))
  have hex := ((realize_arithmeticModelNumeric relation hR _ _ _).mp hnum).2.2.2.2
  obtain ⟨ω',z',A,M,ha'⟩ := (arithmeticExistenceFormula_iff relation hR).mp hex
  obtain ⟨hω',hz'⟩ := arithmeticGraphAxioms_names relation hR (0 : Fin 4) 1 2 3 ![ω',z',A,M] ha'
  have hω := standardOmegaFormula_unique relation hR he hω' hstd.1
  have hz' := emptyFormula_unique relation hR he hz' hstd.2.1
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one] at hω hz'
  subst ω'
  subst z'
  obtain ⟨R₁,S₁,F₁,V₁,I₁,G₁,hr,hf,hI,hG,hTyped⟩ :=
    exists_globalAssignment_codes_with_graph pi relation ht hstd he ha' d s a m z E hz hs ha hm
  have hrel : (fun i j => decodedBinary R₁ (E i).val (E j).val) = relation := by
    funext i j; exact propext (hr i j)
  have hstd₁ : letI := natMembershipStructure (fun i j => decodedBinary R₁ (E i).val (E j).val);
      StandardOmegaWitness (fun i j => decodedBinary R₁ (E i).val (E j).val)
        (omegaIndex e hw) (zeroIndex e hn) (numeralIndex e hn) := by
    have hstr := congrArg natMembershipStructure hrel
    rw [hstr,hrel]
    exact hstd
  have he₁ : ∀ x y, (∀ u, decodedBinary R₁ (E u).val (E x).val ↔
      decodedBinary R₁ (E u).val (E y).val) → x = y := by
    simpa only [hr] using he
  have hc₁ : GlobalAssignmentData pi d E R₁ F₁ I₁ G₁ := by
    refine ⟨omegaIndex e hw,zeroIndex e hn,numeralIndex e hn,hstd₁,he₁,hf,?_,?_⟩
    · simpa only [hrel] using hI
    · simpa only [hrel] using hG
  exact ⟨R₁,S₁,F₁,V₁,I₁,G₁,hc₁,hTyped,fun x hx => (hI (pi x)).mpr ⟨x,hD' hx,rfl⟩⟩


/-- Original native inclusion gives exact finite assignment extension for the same global map,
with equality of actual trace degrees across the models. -/
theorem globalAssignmentExtension
    (pi : ClassicalDegree ≃o ClassicalDegree)
    (d : RelationCode 1) (s : RelationCode 2) (a m : RelationCode 3)
    (z : ClassicalDegree) (E : ℕ ≃ DecodedDomain d)
    (hz : (E 0).val = z)
    (hs : ∀ i j, decodedBinary s (E i).val (E j).val ↔ j = i+1)
    (ha : ∀ i j k, decodedTernary a (E i).val (E j).val (E k).val ↔ k = i+j)
    (hm : ∀ i j k, decodedTernary m (E i).val (E j).val (E k).val ↔ k = i*j)
    (R₀ F₀ R₁ F₁ : RelationCode 2)
    (ω₀ z₀ ω₁ z₁ : ℕ) (f₀ f₁ : ℕ → ℕ)
    (h₀ : letI := natMembershipStructure (fun i j => decodedBinary R₀ (E i).val (E j).val);
      StandardOmegaWitness (fun i j => decodedBinary R₀ (E i).val (E j).val) ω₀ z₀ f₀)
    (h₁ : letI := natMembershipStructure (fun i j => decodedBinary R₁ (E i).val (E j).val);
      StandardOmegaWitness (fun i j => decodedBinary R₁ (E i).val (E j).val) ω₁ z₁ f₁)
    (he₀ : ∀ x y, (∀ u, decodedBinary R₀ (E u).val (E x).val ↔ decodedBinary R₀ (E u).val (E y).val) → x = y)
    (he₁ : ∀ x y, (∀ u, decodedBinary R₁ (E u).val (E x).val ↔ decodedBinary R₁ (E u).val (E y).val) → x = y)
    (hf₀ : ∀ n u, decodedBinary F₀ (E n).val (E u).val ↔ f₀ n = u)
    (hf₁ : ∀ n u, decodedBinary F₁ (E n).val (E u).val ↔ f₁ n = u)
    (hinc : AbstractDegree.degreeImage (fun i j => decodedBinary R₀ (E i).val (E j).val) ω₀ f₀ ⊆
      AbstractDegree.degreeImage (fun i j => decodedBinary R₁ (E i).val (E j).val) ω₁ f₁)
    (I₀ I₁ : RelationCode 1) (G₀ G₁ : RelationCode 2)
    (hI₀ : ∀ y, decodedUnary I₀ y ↔ y ∈ pi '' AbstractDegree.degreeImage (fun i j => decodedBinary R₀ (E i).val (E j).val) ω₀ f₀)
    (hI₁ : ∀ y, decodedUnary I₁ y ↔ y ∈ pi '' AbstractDegree.degreeImage (fun i j => decodedBinary R₁ (E i).val (E j).val) ω₁ f₁)
    (hG₀ : ∀ x y, decodedBinary G₀ x y ↔ nativeAssignmentGraph (fun i j => decodedBinary R₀ (E i).val (E j).val) ω₀ f₀ d E x (pi.symm y))
    (hG₁ : ∀ x y, decodedBinary G₁ x y ↔ nativeAssignmentGraph (fun i j => decodedBinary R₁ (E i).val (E j).val) ω₁ f₁ d E x (pi.symm y)) :
    (assignmentExtensionFormula d s a m z R₀ F₀ R₁ F₁ I₀ I₁ G₀ G₁).Realize id := by
  let relation₀ := fun i j => decodedBinary R₀ (E i).val (E j).val
  let relation₁ := fun i j => decodedBinary R₁ (E i).val (E j).val
  have hr₀ (x : ClassicalDegree) :
      (interpretedRealFormula (Sum.inl ∘ d) (Sum.inl ∘ R₀) (Sum.inr ())).Realize
        (Sum.elim id (fun _ : Unit => x)) ↔ ∃ i, x = (E i).val ∧ modelReal relation₀ ω₀ i := by
    let := natMembershipStructure relation₀
    have ht := interpretedRealFormula_context (Sum.inl ∘ d) (Sum.inl ∘ R₀) (Sum.inr ())
      (Sum.elim id (fun _ : Unit => x)) id
    exact ht.trans (realize_interpretedRealFormula relation₀ (fun _ => Iff.rfl) d R₀ E
      (fun _ _ => Iff.rfl) h₀ he₀ x)
  have hr₁ (x : ClassicalDegree) :
      (interpretedRealFormula (Sum.inl ∘ d) (Sum.inl ∘ R₁) (Sum.inr ())).Realize
        (Sum.elim id (fun _ : Unit => x)) ↔ ∃ i, x = (E i).val ∧ modelReal relation₁ ω₁ i := by
    let := natMembershipStructure relation₁
    have ht := interpretedRealFormula_context (Sum.inl ∘ d) (Sum.inl ∘ R₁) (Sum.inr ())
      (Sum.elim id (fun _ : Unit => x)) id
    exact ht.trans (realize_interpretedRealFormula relation₁ (fun _ => Iff.rfl) d R₁ E
      (fun _ _ => Iff.rfl) h₁ he₁ x)
  rw [assignmentExtensionFormula,realize_localAssignmentExtensionFormula]
  refine ⟨?_,?_⟩
  · intro y hy
    obtain ⟨v,hv,rfl⟩ := (hI₀ y).mp hy
    exact (hI₁ (pi v)).mpr ⟨v,hinc hv,rfl⟩
  · intro x hx
    obtain ⟨i,rfl,hi⟩ := (hr₀ x).mp hx
    obtain ⟨j,hj⟩ := hinc (show ClassicalDegree.ofSet (modelTrace relation₀ f₀ i) ∈
      AbstractDegree.degreeImage relation₀ ω₀ f₀ from ⟨⟨i,hi⟩,rfl⟩)
    refine ⟨(E j.val).val,(hr₁ _).mpr ⟨j.val,rfl,j.property⟩,?_,?_⟩
    · apply (realize_modelTraceEquivalentFormula (Sum.inl ∘ d) (Sum.inl ∘ s)
        (Sum.inl ∘ a) (Sum.inl ∘ m) (Sum.inl z)
        (Sum.inl ∘ R₀) (Sum.inl ∘ F₀) (Sum.inr (0 : Fin 2))
        (Sum.inl ∘ R₁) (Sum.inl ∘ F₁) (Sum.inr 1)
        (Sum.elim id ![(E i).val,(E j.val).val]) E hz hs ha hm f₀ f₁ hf₀ hf₁ i j.val rfl rfl).mpr
      exact (ClassicalDegree.ofSet_eq_iff _ _).mp hj.symm
    · intro y
      simp only [Function.id_comp]
      rw [hG₀,hG₁]
      constructor
      · rintro ⟨k,hk,hki,hy⟩
        have hki' : k = i := E.injective (Subtype.ext hki.symm)
        subst k
        exact ⟨j.val,j.property,rfl,hy.trans hj.symm⟩
      · rintro ⟨k,hk,hkj,hy⟩
        have hkj' : k = j.val := E.injective (Subtype.ext hkj.symm)
        subst k
        exact ⟨i,hi,rfl,hy.trans hj⟩


/-- A given assignment under the same original global map extends to an actual typed assignment
containing any new degree in its range. Its entire original native graph is preserved, without an
embedding of membership models. -/
theorem exists_globalAssignment_stage
    (pi : ClassicalDegree ≃o ClassicalDegree)
    (d : RelationCode 1) (s : RelationCode 2) (a m : RelationCode 3)
    (z : ClassicalDegree) (E : ℕ ≃ DecodedDomain d)
    (hz : (E 0).val = z)
    (hs : ∀ i j, decodedBinary s (E i).val (E j).val ↔ j = i+1)
    (ha : ∀ i j k, decodedTernary a (E i).val (E j).val (E k).val ↔ k = i+j)
    (hm : ∀ i j k, decodedTernary m (E i).val (E j).val (E k).val ↔ k = i*j)
    (R₀ F₀ : RelationCode 2) (I₀ : RelationCode 1) (G₀ : RelationCode 2)
    (h₀ : GlobalAssignmentData pi d E R₀ F₀ I₀ G₀) (q : ClassicalDegree) :
    ∃ R₁ S₁ F₁ : RelationCode 2, ∃ V₁ I₁ : RelationCode 1, ∃ G₁ : RelationCode 2,
      GlobalAssignmentData pi d E R₁ F₁ I₁ G₁ ∧
      (typedAssignmentFormula d s a m z R₁ S₁ F₁ V₁ I₁ G₁).Realize id ∧
      decodedUnary I₁ q ∧
      (assignmentExtensionFormula d s a m z R₀ F₀ R₁ F₁ I₀ I₁ G₀ G₁).Realize id := by
  obtain ⟨ω₀,z₀,f₀,hstd₀,he₀,hf₀,hI₀,hG₀⟩ := h₀
  let relation₀ := fun i j => decodedBinary R₀ (E i).val (E j).val
  let D := insert (pi.symm q) (AbstractDegree.degreeImage relation₀ ω₀ f₀)
  have hD : D.Countable := (AbstractDegree.degreeImage_countable relation₀ ω₀ f₀).insert (pi.symm q)
  obtain ⟨R₁,S₁,F₁,V₁,I₁,G₁,hc₁,hTyped,hD'⟩ :=
    exists_globalTypedAssignment pi d s a m z E hz hs ha hm D hD
  have hc₁' := hc₁
  obtain ⟨ω₁,z₁,f₁,hstd₁,he₁,hf₁,hI₁,hG₁⟩ := hc₁'
  have hinc : AbstractDegree.degreeImage relation₀ ω₀ f₀ ⊆
      AbstractDegree.degreeImage (fun i j => decodedBinary R₁ (E i).val (E j).val) ω₁ f₁ := by
    intro x hx
    obtain ⟨v,hv,he⟩ := (hI₁ (pi x)).mp (hD' x (Set.mem_insert_of_mem (pi.symm q) hx))
    exact pi.injective he ▸ hv
  refine ⟨R₁,S₁,F₁,V₁,I₁,G₁,hc₁,hTyped,by simpa only [pi.apply_symm_apply] using hD' (pi.symm q) (Set.mem_insert (pi.symm q) _),?_⟩
  exact globalAssignmentExtension pi d s a m z E hz hs ha hm
    R₀ F₀ R₁ F₁ ω₀ z₀ ω₁ z₁ f₀ f₁ hstd₀ hstd₁ he₀ he₁ hf₀ hf₁ hinc
    I₀ I₁ G₀ G₁ hI₀ hI₁ hG₀ hG₁

end TuringJump.OrderLanguage
