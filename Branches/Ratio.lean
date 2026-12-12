import Branches.Rigidity

namespace Branches
open Near

private theorem floorGeom {x b : Nat} (hx : 2 ≤ x) (hb : 0 < b) :
    (x+1)*x^b ≤ x*geom x b ∧ ((x+1)*x^b = x*geom x b → b=1) := by
  cases b with
  | zero => omega
  | succ b =>
    have e := Nat.mul_le_mul_left x (geom_ge x b)
    have h : (x+1)*x^(b+1) = x*x^b+x*x^(b+1) := by
      rw [Nat.add_mul,Nat.one_mul,Nat.add_comm,Nat.pow_succ']
    rw [h,geomSucc,Nat.mul_add]
    refine ⟨by omega,fun eq => ?_⟩
    by_cases bp : 0 < b
    · have := Nat.mul_lt_mul_of_pos_left (geom_gt x b bp) (show 0 < x by omega)
      omega
    omega

def Interval (A B x y : Nat) :=
  A*((x+1)*(y+1)) ≤ B*(x*y) ∧ B*((x-1)*(y-1)) < A*(x*y)

theorem bounds {A B x y b c : Nat} (ha : 0 < A) (hx : 2 ≤ x) (hy : 2 ≤ y)
    (hb : 0 < b) (hc : 0 < c)
    (eq : A*(geom x b * geom y c) = B*(x^b*y^c)) :
    Interval A B x y ∧ (A*((x+1)*(y+1)) = B*(x*y) → b=1 ∧ c=1) := by
  have xp : 0 < x^b := Nat.pow_pos (by omega)
  have yp : 0 < y^c := Nat.pow_pos (by omega)
  have xy := Nat.mul_pos xp yp
  obtain ⟨e1,e2⟩ := floorGeom hx hb
  obtain ⟨f1,f2⟩ := floorGeom hy hc
  have e3 : A*((x+1)*(y+1))*(x^b*y^c) = A*((x+1)*x^b*((y+1)*y^c)) := by ac_rfl
  have f3 : B*(x*y)*(x^b*y^c) = A*(x*geom x b*(y*geom y c)) := by
    rw [Nat.mul_right_comm,← eq]; ac_rfl
  refine ⟨⟨Nat.le_of_mul_le_mul_right ?_ xy,Nat.lt_of_mul_lt_mul_right (a := x^b*y^c) ?_⟩,?_⟩
  · rw [e3,f3]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul e1 f1)
  · have a := geom_id x b hx
    have d := geom_id y c hy
    rw [Nat.mul_right_comm,← eq]
    calc
      _ = A*((geom x b*(x-1))*(geom y c*(y-1))) := by ac_rfl
      _ < A*((x^b*x)*(y^c*y)) := Nat.mul_lt_mul_of_pos_left
        (Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega)
          (Nat.mul_pos yp (by omega))) ha
      _ = _ := by ac_rfl
  intro e
  have g := congrArg (· * (x^b*y^c)) e
  rw [e3,f3] at g
  have w := Nat.mul_left_cancel ha g
  have p1 := Nat.mul_pos (show 0 < x+1 by omega) xp
  have p2 := Nat.mul_pos (show 0 < y+1 by omega) yp
  constructor
  · apply e2
    apply Nat.le_antisymm e1
    apply Nat.le_of_mul_le_mul_right _ p2
    rw [w]; exact Nat.mul_le_mul_left _ f1
  · apply f2
    apply Nat.le_antisymm f1
    apply Nat.le_of_mul_le_mul_left _ p1
    rw [w]; exact Nat.mul_le_mul_right _ e1

theorem Interval.flip {A B x y : Nat} (h : Interval A B x y) : Interval A B y x := by
  unfold Interval
  rw [Nat.mul_comm (y+1),Nat.mul_comm y x,Nat.mul_comm (y-1)]; exact h

private theorem gap {A y R : Nat} (hr : 4096 ≤ R) (ha : R ≤ A+1) (hy : R+3 ≤ y) :
    R*A*A*y < (A+1)*(R+1)*((A-1)*(y-1)) := by
  obtain ⟨u,eu⟩ := Nat.exists_eq_add_of_le (show R-1 ≤ A by omega)
  obtain ⟨v,ev⟩ := Nat.exists_eq_add_of_le hy
  obtain ⟨w,ew⟩ := Nat.exists_eq_add_of_le (show 10 ≤ R by omega)
  subst A y R
  simp only [show ∀ k : Nat, 10+k-1 = 9+k by omega,
    show 9+w+u-1=8+w+u by omega,show 10+w+3+v-1=12+w+v by omega]
  grind

theorem noSingle {A R T y : Nat} (hr : 4096 ≤ R) (ht : 1 ≤ T) (ea : A+1 = R*T)
    (oy : ¬ 2 ∣ y) (er : 2 ∣ R) (ne : y ≠ R+1)
    (it : Interval A (T*(R+1)) A y) : False := by
  have ha : R ≤ A+1 := by have := Nat.mul_le_mul_left R ht; omega
  have a := it.1
  rw [show T*(R+1)*(A*y) = A*(T*(R+1)*y) by ac_rfl] at a
  have h := Nat.le_of_mul_le_mul_left a (show 0 < A by omega)
  rw [ea,show R*T*(y+1)=T*(R*(y+1)) by ac_rfl,Nat.mul_assoc T] at h
  have ry := Nat.le_of_mul_le_mul_left h ht
  rw [Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.one_mul] at ry
  have l := gap hr ha (by omega : R+3 ≤ y)
  have b := Nat.mul_lt_mul_of_pos_left it.2 (show 0 < R by omega)
  rw [← Nat.mul_assoc R,← Nat.mul_assoc R T,← ea] at b
  rw [show R*A*A*y = R*(A*(A*y)) by ac_rfl] at l
  omega

private theorem ceiling {x y : Nat} (hy : 100 ≤ y) (he : x+2 = 3*y) :
    3*x*y*(x*y) < (3*x*y+1+8*(x+1))*((x-1)*(y-1)) := by
  obtain ⟨w,ew⟩ := Nat.exists_eq_add_of_le (show 10 ≤ y by omega)
  rw [show x=28+3*w by omega,ew,show 28+3*w-1=27+3*w by omega,show 10+w-1=9+w by omega]
  grind

theorem forcePair {R T x y b c h s : Nat} (hr : 4096 ≤ R) (er : R = 2^h) (et : T = 2^s)
    (hy : R ≤ 2*y) (ex : x+2=3*y) (eq : 3*x*y+1=R*T)
    (v : Interval (3*x*y) (T*(R+1)) x y ∧
      (3*x*y*((x+1)*(y+1))=T*(R+1)*(x*y) → b=1 ∧ c=1)) :
    x+1 = 4*R ∧ T=16*R ∧ b=1 ∧ c=1 := by
  have sq : (x+1)^2 = R*T := by
    rw [← eq,Nat.mul_right_comm 3 x y,← ex]; grind
  have id : 3*((x+1)*(y+1)) = R*T+4*(x+1) := by
    rw [← eq]
    grind
  have id' : T*(R+1) = R*T+T := by grind
  have e := v.1.1
  rw [show 3*x*y*((x+1)*(y+1))=3*((x+1)*(y+1))*(x*y) by ac_rfl,id,id'] at e
  have p := Nat.mul_pos (by omega : 0 < x) (by omega : 0 < y)
  have l := Nat.le_of_mul_le_mul_right e p
  have u : T < 8*(x+1) := by
    apply Nat.lt_of_not_ge
    intro hn
    have h0 := Nat.mul_le_mul_right ((x-1)*(y-1))
      (show 3*x*y+1+8*(x+1) ≤ T*(R+1) by omega)
    have := ceiling (by omega : 100 ≤ y) ex
    have := v.1.2
    omega
  have dd : x+1 ∣ 2^(h+s) := by
    rw [Nat.pow_add,← er,← et,← sq,Nat.pow_two]; exact Nat.dvd_mul_right _ _
  obtain ⟨k,hk⟩ := powerOnly primeTwo (by omega) dd
  have et4 : T=4*(x+1) := by
    have d : 2^s ∣ 2^(k+2) := by
      apply Nat.pow_dvd_pow
      by_cases hs : k+3 ≤ s
      · have h0 := Nat.pow_le_pow_right (by decide : 0 < 2) hs
        rw [Nat.pow_add,← hk,← et,show 2^3=8 by decide] at h0; omega
      omega
    rw [Nat.pow_add,← hk,← et,show 2^2=4 by decide] at d
    have := Nat.le_of_dvd (by omega : 0 < (x+1)*4) d
    omega
  have ex4 : x+1 = 4*R := by
    apply Nat.mul_right_cancel (show 0 < x+1 by omega)
    rw [← Nat.pow_two,sq,et4]; ac_rfl
  refine ⟨ex4,by omega,v.2 ?_⟩
  rw [show 3*x*y*((x+1)*(y+1))=3*((x+1)*(y+1))*(x*y) by ac_rfl,id,id',et4]

end Branches
