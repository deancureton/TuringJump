module

public import TuringJump.OrderLanguage.TypedAssignmentGraphRealization

/-! Exact finite assignment realizations of a given global order automorphism. These results do
not construct a global automorphism or a generic programme. -/

@[expose] public section
namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language Models Coding Coding.MembershipSyntax

theorem exists_globalAssignment_codes_with_graph
    (pi : ClassicalDegree ≃o ClassicalDegree)
    (relation : ℕ → ℕ → Prop)
    (hmodel : letI := natMembershipStructure relation; ℕ ⊨ membershipTheory) {ω z' A M : ℕ} {f : ℕ → ℕ}
    (h : letI := natMembershipStructure relation; StandardOmegaWitness relation ω z' f)
    (hExt : ∀ x y, (∀ u, relation u x ↔ relation u y) → x = y)
    (hLiteral : letI := natMembershipStructure relation;
      (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize ![ω,z',A,M])
    (d : RelationCode 1) (s : RelationCode 2) (a m : RelationCode 3)
    (z : ClassicalDegree) (E : ℕ ≃ DecodedDomain d)
    (hz : (E 0).val = z)
    (hs : ∀ i j, decodedBinary s (E i).val (E j).val ↔ j = i+1)
    (ha : ∀ i j k, decodedTernary a (E i).val (E j).val (E k).val ↔ k = i+j)
    (hm : ∀ i j k, decodedTernary m (E i).val (E j).val (E k).val ↔ k = i*j) :
    ∃ R S F : RelationCode 2, ∃ V I : RelationCode 1, ∃ G : RelationCode 2,
      (∀ i j, decodedBinary R (E i).val (E j).val ↔ relation i j) ∧
      (∀ n u, decodedBinary F (E n).val (E u).val ↔ f n = u) ∧
      (∀ y, decodedUnary I y ↔ y ∈ pi '' AbstractDegree.degreeImage relation ω f) ∧
      (∀ x y, decodedBinary G x y ↔ nativeAssignmentGraph relation ω f d E x (pi.symm y)) ∧
      (typedAssignmentFormula d s a m z R S F V I G).Realize id := by
  obtain ⟨R,S,F,V,I₀,G₀,hr,hf,hI₀,hG₀,hTyped⟩ :=
    exists_typedAssignment_codes_with_graph relation hmodel h hExt hLiteral d s a m z E hz hs ha hm
  obtain ⟨I,hI⟩ := exists_unary_code (pi '' AbstractDegree.degreeImage relation ω f)
    ((AbstractDegree.degreeImage_countable relation ω f).image pi)
  let tuple (n : ℕ) : Fin 2 → ClassicalDegree :=
    ![(E n).val,pi (ClassicalDegree.ofSet (modelTrace relation f n))]
  obtain ⟨G,hG'⟩ := exists_relation_formula_parameters 2
    (tuple '' {n | modelReal relation ω n})
    ((Set.to_countable {n | modelReal relation ω n}).image tuple)
  have hG (x y) : decodedBinary G x y ↔
      nativeAssignmentGraph relation ω f d E x (pi.symm y) := by
    rw [decodedBinary,decodedRelation,hG']
    constructor
    · rintro ⟨n,hn,he⟩
      refine ⟨n,hn,(congrFun he 0).symm,?_⟩
      have hy : pi (ClassicalDegree.ofSet (modelTrace relation f n)) = y := congrFun he 1
      exact (congrArg pi.symm hy).symm.trans (pi.symm_apply_apply _)
    · rintro ⟨n,hn,hx,hy⟩
      refine ⟨n,hn,?_⟩
      funext i
      fin_cases i
      · exact hx.symm
      · exact (congrArg pi hy).symm.trans (pi.apply_symm_apply y)
  have hIt (y) : decodedUnary I y ↔ decodedUnary I₀ (pi.symm y) := by
    rw [hI,hI₀]
    constructor
    · rintro ⟨a,ha,rfl⟩
      simpa using ha
    · intro hy
      exact ⟨pi.symm y,hy,pi.apply_symm_apply y⟩
  have hGt (x y) : decodedBinary G x y ↔ decodedBinary G₀ x (pi.symm y) :=
    (hG x y).trans (hG₀ x (pi.symm y)).symm
  obtain ⟨hArithmetic,hIdeal₀,hAssignment₀⟩ :=
    (show (arithmeticModelFormula d s a m z R S F V).Realize id ∧
      (idealCodeFormula I₀).Realize id ∧ (assignmentFormula d R I₀ G₀).Realize id from
      (Formula.realize_inf.mp hTyped).imp_right Formula.realize_inf.mp)
  have hi₀ := (realize_idealCodeFormula I₀ id).mp hIdeal₀
  have hi : DegreeIdeal (decodedUnary I) := by
    refine ⟨?_,?_,?_⟩
    · obtain ⟨x,hx⟩ := hi₀.1
      exact ⟨pi x,(hIt _).mpr (by simpa using hx)⟩
    · intro x y hxy hy
      exact (hIt x).mpr (hi₀.2.1 _ _ (pi.symm.monotone hxy) ((hIt y).mp hy))
    · intro x y hx hy
      obtain ⟨w,hw,hxw,hyw⟩ := hi₀.2.2 _ _ ((hIt x).mp hx) ((hIt y).mp hy)
      exact ⟨pi w,(hIt _).mpr (by simpa using hw),
        by simpa using pi.monotone hxw,by simpa using pi.monotone hyw⟩
  have hg₀ := (realize_assignmentFormula d R I₀ G₀).mp hAssignment₀
  have hg : (assignmentFormula d R I G).Realize id := by
    apply (realize_assignmentFormula d R I G).mpr
    refine ⟨?_,?_,?_,?_⟩
    · intro x y hxy
      have hc := hg₀.1 x (pi.symm y) ((hGt x y).mp hxy)
      exact ⟨hc.1,(hIt y).mpr hc.2⟩
    · intro x hx
      obtain ⟨y,hy⟩ := hg₀.2.1 x hx
      exact ⟨pi y,(hGt x _).mpr (by simpa using hy)⟩
    · intro y hy
      obtain ⟨x,hx⟩ := hg₀.2.2.1 _ ((hIt y).mp hy)
      exact ⟨x,(hGt x y).mpr hx⟩
    · intro x x' y y' hxy hx'y'
      exact pi.symm.le_iff_le.symm.trans
        (hg₀.2.2.2 x x' (pi.symm y) (pi.symm y') ((hGt _ _).mp hxy) ((hGt _ _).mp hx'y'))
  exact ⟨R,S,F,V,I,G,hr,hf,hI,hG,Formula.realize_inf.mpr
    ⟨hArithmetic,Formula.realize_inf.mpr ⟨(realize_idealCodeFormula I id).mpr hi,hg⟩⟩⟩

end TuringJump.OrderLanguage
