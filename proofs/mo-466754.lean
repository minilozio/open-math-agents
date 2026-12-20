import OMAStatements.S_mo_466754

/-!
Lozio. Counterexample for the ordinary right adjoint question.
Source https://mathoverflow.net/questions/466754 by Ilk.

This adapts my earlier two-sorted construction from batch 272592 to
the general elementary-topos statement. Use presheaves on one and two
discrete points for the two topoi. In the first sort T adds a Boolean
writer, and in the second sort it acts as the identity. Multiplying by
the object with one point in the first sort and no points in the second
would let an exponential represent every coloring of the first sort.
An algebra map must respect the Boolean flip on free algebras, ruling
out a coloring that separates a flipped pair but identifies the pair.
-/

open CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_466754

namespace Lozio

universe u

abbrev One := (Discrete Unit)ᵒᵖ ⥤ Type u
abbrev Two := (Discrete Bool)ᵒᵖ ⥤ Type u

lemma toposOne : IsElementaryTopos One.{u} :=
  ⟨inferInstance,inferInstance, inferInstance,⟨inferInstance⟩⟩

lemma toposTwo : IsElementaryTopos Two.{u} :=
  ⟨inferInstance,inferInstance, inferInstance,⟨inferInstance⟩⟩

def atIdx {I : Type} (b : I) := op (Discrete.mk b)

lemma same {I : Type} {i j : (Discrete I)ᵒᵖ} (f : i ⟶ j) : i = j :=
  unop_injective (Discrete.ext (Discrete.eq_of_hom f.unop).symm)

def maps {I : Type} {F G : (Discrete I)ᵒᵖ ⥤ Type u}
    (m : ∀ i, F.obj i ⟶ G.obj i) : F ⟶ G where
  app := m
  naturality := by
    intro i j f
    cases same f
    rw [Subsingleton.elim f (𝟙 i)]
    simp

abbrev El (X : One) := X.obj (atIdx ())
abbrev L (A : Two) := A.obj (atIdx false)
abbrev R (A : Two) := A.obj (atIdx true)

def one (X : Type u) : One := (Functor.const _).obj X

def two (X Y : Type u) : Two where
  obj i := if i.unop.as then Y else X
  map f := eqToHom (congrArg (fun i : (Discrete Bool)ᵒᵖ => if i.unop.as then Y else X) (same f))
  map_id := by intros; simp
  map_comp := by intros; simp

def lift1 {X Y : One} (f : El X ⟶ El Y) : X ⟶ Y :=
  maps (by rintro ⟨⟨⟨⟩⟩⟩; exact f)

def lift2 {X Y : Two} (f : L X ⟶ L Y) (g : R X ⟶ R Y) : X ⟶ Y :=
  maps (by rintro ⟨⟨b⟩⟩; cases b; exact f; exact g)

lemma ext1 {X Y : One} {f g : X ⟶ Y} (h : f.app (atIdx ()) = g.app (atIdx ())) : f = g := by
  apply NatTrans.ext
  funext i
  obtain ⟨⟨⟨⟩⟩⟩ := i
  exact h

lemma ext2 {X Y : Two} {f g : X ⟶ Y}
    (h : f.app (atIdx false) = g.app (atIdx false))
    (k : f.app (atIdx true) = g.app (atIdx true)) : f = g := by
  apply NatTrans.ext
  funext i
  obtain ⟨⟨b⟩⟩ := i
  cases b
  · exact h
  · exact k

def diag : One.{u} ⥤ Two.{u} where
  obj X := two (El X) (El X)
  map h := lift2 (h.app (atIdx ())) (h.app (atIdx ()))
  map_id _ := ext2 rfl rfl
  map_comp _ _ := ext2 rfl rfl

def writer : One.{u} ⥤ Two.{u} where
  obj X := two (El X × Bool) (El X)
  map f := lift2 (↾fun a => (f.app (atIdx ()) a.1, a.2)) (f.app (atIdx ()))
  map_id _ := ext2 rfl rfl
  map_comp _ _ := ext2 rfl rfl

def readout : Two.{u} ⥤ One.{u} where
  obj A := one ((Bool → L A) × R A)
  map f := lift1 (↾fun a => (fun b => f.app (atIdx false) (a.1 b), f.app (atIdx true) a.2))
  map_id _ := ext1 rfl
  map_comp _ _ := ext1 rfl

def writerAdj : writer.{u} ⊣ readout.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X A =>
        { toFun := fun h => lift1 (↾fun x =>
            (fun b => h.app (atIdx false) (x,b), h.app (atIdx true) x))
          invFun := fun k => lift2 (↾fun a => (k.app (atIdx ()) a.1).1 a.2)
            (↾fun x => (k.app (atIdx ()) x).2)
          left_inv := fun _ => ext2 rfl rfl
          right_inv := fun _ => ext1 rfl }
      homEquiv_naturality_left_symm := by intros; exact ext2 rfl rfl
      homEquiv_naturality_right := by intros; exact ext1 rfl }

def put {X Y : One.{u}} (f : diag.obj X ⟶ writer.obj Y) :
    writer.obj X ⟶ writer.obj Y :=
  lift2 (↾fun a => ((f.app (atIdx false) a.1).1, (f.app (atIdx false) a.1).2 ^^ a.2))
    (f.app (atIdx true))

def M : RelativeMonad diag.{u} writer where
  unit X := lift2 (↾fun x => (x,false)) (𝟙 (El X))
  extend := put
  extend_unit := by
    intro X
    refine ext2 ?_ rfl
    apply ConcreteCategory.hom_ext
    rintro ⟨x,b⟩
    change (x, false ^^ b) = (x,b)
    rw [Bool.false_xor]
  unit_extend := by
    intro X Y f
    refine ext2 ?_ rfl
    apply ConcreteCategory.hom_ext
    intro x
    change ((f.app (atIdx false) x).1, (f.app (atIdx false) x).2 ^^ false) =
      f.app (atIdx false) x
    rw [Bool.xor_false]
    rfl
  extend_comp := by
    intro X Y Z f g
    refine ext2 ?_ rfl
    apply ConcreteCategory.hom_ext
    rintro ⟨x,b⟩
    let r := f.app (atIdx false) x
    let s := g.app (atIdx false) r.1
    change (s.1, (s.2 ^^ r.2) ^^ b) = (s.1, s.2 ^^ (r.2 ^^ b))
    rw [Bool.xor_assoc]
  map_eq := by
    intro X Y f
    refine ext2 ?_ rfl
    apply ConcreteCategory.hom_ext
    rintro ⟨x,b⟩
    change (f.app (atIdx ()) x,false ^^ b) = (f.app (atIdx ()) x,b)
    rw [Bool.false_xor]

abbrev EM := M.{u}.Algebra

def free (X : One.{u}) : EM.{u} where
  carrier := writer.obj X
  action := M.extend
  unit_action := M.unit_extend
  action_comp := M.extend_comp

def bare (X : Type u) : EM.{u} where
  carrier := two X PEmpty.{u+1}
  action f := lift2 (↾fun p => f.app (atIdx false) p.1) (f.app (atIdx true))
  unit_action := by intros; exact ext2 rfl rfl
  action_comp := by intros; exact ext2 rfl rfl

abbrev left (A : EM) := L A.carrier
abbrev right (A : EM) := R A.carrier

def first {A B : EM} (h : A ⟶ B) : left A → left B :=
  fun x => h.val.app (atIdx false) x

lemma first_comp {A B C : EM} (f : A ⟶ B) (g : B ⟶ C) (x : left A) :
    first (f ≫ g) x = first g (first f x) := rfl

lemma extEmpty {A B : EM.{u}} (e : right A → PEmpty.{u+1}) {f g : A ⟶ B}
    (h : ∀ a, first f a = first g a) : f = g := by
  apply Subtype.ext
  apply ext2
  · exact ConcreteCategory.hom_ext _ _ h
  · apply ConcreteCategory.hom_ext
    intro x
    exact (e x).elim

def arbitraryFirst {A B : EM.{u}} (e : right A → PEmpty.{u+1}) (f : left A → left B) : A ⟶ B :=
  ⟨lift2 (↾f) (↾fun a => (e a).elim), by
    intro X g
    apply ext2
    · apply ConcreteCategory.hom_ext
      intro t
      exact (e (g.app (atIdx true) t.1)).elim
    · apply ConcreteCategory.hom_ext
      intro x
      exact (e (g.app (atIdx true) x)).elim⟩

abbrev probe := bare PUnit.{u+1}
abbrev colors := bare (ULift.{u} Bool)
abbrev generators := free (one (ULift.{u} Bool))

def point {A : EM.{u}} (x : left A) : probe ⟶ A :=
  arbitraryFirst id (fun _ => x)

lemma probe_eq {A B : EM.{u}} (f : A ⟶ B) (a b : left A) :
    point a ≫ f = point b ≫ f ↔ first f a = first f b := by
  constructor
  · intro h
    exact congrArg (fun z : probe ⟶ B => first z PUnit.unit) h
  · intro h
    exact extEmpty id (fun _ => h)

def label (b : Bool) : diag.obj (one PUnit.{u+1}) ⟶ generators.{u}.carrier :=
  lift2 (↾fun _ => (ULift.up b, false)) (↾fun _ => ULift.up false)

lemma respectsFlip {B : EM.{u}} (h : generators ⟶ B)
    (h0 : first h (ULift.up false,false) = first h (ULift.up true,false)) :
    first h (ULift.up false,true) = first h (ULift.up true,true) := by
  have he : label false ≫ h.val = label true ≫ h.val := by
    refine ext2 ?_ rfl
    apply ConcreteCategory.hom_ext
    intro _
    exact h0
  have ha : generators.action (label false) ≫ h.val =
      generators.action (label true) ≫ h.val := by
    rw [h.property, h.property, he]
  exact congrArg (fun z : writer.obj (one PUnit.{u+1}) ⟶ B.carrier =>
    z.app (atIdx false) (PUnit.unit,true)) ha

section

variable [HasBinaryProducts EM.{u}]

noncomputable def paint {A : EM.{u}} (z : left A → Bool) : probe ⨯ A ⟶ colors :=
  arbitraryFirst (fun a => (prod.fst (X := probe) (Y := A)).val.app (atIdx true) a)
    (fun t => ULift.up (z (first prod.snd t)))

lemma paintPoint {A : EM.{u}} (z : left A → Bool) (x : left A) :
    (prod.functor.obj probe).map (point x) ≫ paint z =
      prod.fst ≫ point (A := colors) (ULift.up (z x)) := by
  apply extEmpty (fun a => (prod.fst (X := probe) (Y := probe)).val.app (atIdx true) a)
  intro t
  change ULift.up.{u} (z (first prod.snd (first (prod.map (𝟙 probe) (point x)) t))) =
    ULift.up (z x)
  rw [← first_comp, prod.map_snd]
  rfl

lemma paint_eq {A : EM.{u}} (z : left A → Bool) (x y : left A) :
    (prod.functor.obj probe).map (point x) ≫ paint z =
      (prod.functor.obj probe).map (point y) ≫ paint z ↔ z x = z y := by
  rw [paintPoint, paintPoint]
  constructor
  · intro h
    let u : probe.{u} ⟶ probe ⨯ probe := prod.lift (𝟙 _) (𝟙 _)
    exact congrArg (fun k : probe ⨯ probe ⟶ colors =>
      (first (u ≫ k) PUnit.unit).down) h
  · intro h
    rw [h]

lemma obstruction : ¬ (prod.functor.obj probe.{u}).IsLeftAdjoint := by
  intro h
  obtain ⟨G,⟨adj⟩⟩ := h.exists_rightAdjoint
  let z : left generators.{u} → Bool := fun a => a.1.down && a.2
  let f := (adj.homEquiv generators colors) (paint z)
  have he (x y : left generators.{u}) : first f x = first f y ↔ z x = z y := by
    rw [← probe_eq f, ← paint_eq]
    unfold f
    erw [← adj.homEquiv_naturality_left (point x) (paint z),
      ← adj.homEquiv_naturality_left (point y) (paint z)]
    exact (adj.homEquiv _ _).injective.eq_iff
  have hf := (he (ULift.up false,true) (ULift.up true,true)).mp
    (respectsFlip f ((he (ULift.up false,false) (ULift.up true,false)).mpr rfl))
  exact Bool.false_ne_true hf

end

lemma failure : ¬ IsElementaryTopos EM.{u} := by
  rintro ⟨_,_,cart,⟨closed⟩⟩
  let : CartesianMonoidalCategory EM.{u} := cart
  let : MonoidalClosed EM.{u} := closed
  exact obstruction (CartesianMonoidalCategory.isLeftAdjoint_prod_functor probe.{u})

end Lozio

open Lozio in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466754.main) := by
  intro h
  exact failure (h Lozio.diag writer M toposOne toposTwo ⟨readout,⟨writerAdj⟩⟩)
