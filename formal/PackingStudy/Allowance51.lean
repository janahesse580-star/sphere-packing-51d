module

public import PackingStudy.Sign51_00
public import PackingStudy.Sign51_01
public import PackingStudy.Sign51_03
public import PackingStudy.Sign51_07
public import PackingStudy.Sign51_11
public import PackingStudy.Sign51_15
public import PackingStudy.Sign51_19
public import PackingStudy.Caps51_00
public import PackingStudy.Caps51_01
public import PackingStudy.Caps51_02
public import PackingStudy.Caps51_03
public import PackingStudy.Caps51_04

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 80000000
namespace PackingStudy.Shell51
noncomputable section

open PackingBase Form PackingM Annulus
open PackingM.O51

def fees20 : Fees := []
theorem edge20 : Covered 51 22 (residual approx) pt20.val (amount fees20) :=
  Covered.finish sign20

def fees19 : Fees := (794482600388483951613841, y19) :: fees20
theorem edge19 : Covered 51 22 (residual approx) pt19.val (amount fees19) :=
  by
  have he : (1:ℝ)-22/(2*pt20.val) = Caps51.f229.s.val := by
    change _ = ((273:ℕ):ℝ) / ((317:ℕ):ℝ)
    norm_num [pt20,PosRat.val]
  apply edge20.paid (c:=794482600388483951613841) (u:=y19.val) (by norm_num) pt20.pos _ _
    y19.pos.le _ sign19
  · norm_num [pt19,pt20,PosRat.val]
  · norm_num [pt20,PosRat.val]
  · rw [he]
    exact Caps51.ok229

def fees18 : Fees := fees19
theorem edge18 : Covered 51 22 (residual approx) pt18.val (amount fees18) :=
  edge19.free sign18

def fees17 : Fees := (88882265577375273246831, y17) :: fees18
theorem edge17 : Covered 51 22 (residual approx) pt17.val (amount fees17) :=
  by
  have he : (1:ℝ)-22/(2*pt18.val) = Caps51.f203.s.val := by
    change _ = ((247:ℕ):ℝ) / ((291:ℕ):ℝ)
    norm_num [pt18,PosRat.val]
  apply edge18.paid (c:=88882265577375273246831) (u:=y17.val) (by norm_num) pt18.pos _ _
    y17.pos.le _ sign17
  · norm_num [pt17,pt18,PosRat.val]
  · norm_num [pt18,PosRat.val]
  · rw [he]
    exact Caps51.ok203

def fees16 : Fees := (81448160469557133313197, y16) :: fees17
theorem edge16 : Covered 51 22 (residual approx) pt16.val (amount fees16) :=
  by
  have he : (1:ℝ)-22/(2*pt17.val) = Caps51.f202.s.val := by
    change _ = ((123:ℕ):ℝ) / ((145:ℕ):ℝ)
    norm_num [pt17,PosRat.val]
  apply edge17.paid (c:=81448160469557133313197) (u:=y16.val) (by norm_num) pt17.pos _ _
    y16.pos.le _ sign16
  · norm_num [pt16,pt17,PosRat.val]
  · norm_num [pt17,PosRat.val]
  · rw [he]
    exact Caps51.ok202

def fees15 : Fees := fees16
theorem edge15 : Covered 51 22 (residual approx) pt15.val (amount fees15) :=
  edge16.free sign15

def fees14 : Fees := (8073076745867583713102, y14) :: fees15
theorem edge14 : Covered 51 22 (residual approx) pt14.val (amount fees14) :=
  by
  have he : (1:ℝ)-22/(2*pt15.val) = Caps51.f177.s.val := by
    change _ = ((221:ℕ):ℝ) / ((265:ℕ):ℝ)
    norm_num [pt15,PosRat.val]
  apply edge15.paid (c:=8073076745867583713102) (u:=y14.val) (by norm_num) pt15.pos _ _
    y14.pos.le _ sign14
  · norm_num [pt14,pt15,PosRat.val]
  · norm_num [pt15,PosRat.val]
  · rw [he]
    exact Caps51.ok177

def fees13 : Fees := (7347888198421914268162, y13) :: fees14
theorem edge13 : Covered 51 22 (residual approx) pt13.val (amount fees13) :=
  by
  have he : (1:ℝ)-22/(2*pt14.val) = Caps51.f176.s.val := by
    change _ = ((5:ℕ):ℝ) / ((6:ℕ):ℝ)
    norm_num [pt14,PosRat.val]
  apply edge14.paid (c:=7347888198421914268162) (u:=y13.val) (by norm_num) pt14.pos _ _
    y13.pos.le _ sign13
  · norm_num [pt13,pt14,PosRat.val]
  · norm_num [pt14,PosRat.val]
  · rw [he]
    exact Caps51.ok176

def fees12 : Fees := fees13
theorem edge12 : Covered 51 22 (residual approx) pt12.val (amount fees12) :=
  edge13.free sign12

def fees11 : Fees := (569379356453929929961, y11) :: fees12
theorem edge11 : Covered 51 22 (residual approx) pt11.val (amount fees11) :=
  by
  have he : (1:ℝ)-22/(2*pt12.val) = Caps51.f151.s.val := by
    change _ = ((195:ℕ):ℝ) / ((239:ℕ):ℝ)
    norm_num [pt12,PosRat.val]
  apply edge12.paid (c:=569379356453929929961) (u:=y11.val) (by norm_num) pt12.pos _ _
    y11.pos.le _ sign11
  · norm_num [pt11,pt12,PosRat.val]
  · norm_num [pt12,PosRat.val]
  · rw [he]
    exact Caps51.ok151

def fees10 : Fees := fees11
theorem edge10 : Covered 51 22 (residual approx) pt10.val (amount fees10) :=
  edge11.free sign10

def fees9 : Fees := (33248528603244816589, y9) :: fees10
theorem edge9 : Covered 51 22 (residual approx) pt9.val (amount fees9) :=
  by
  have he : (1:ℝ)-22/(2*pt10.val) = Caps51.f126.s.val := by
    change _ = ((85:ℕ):ℝ) / ((107:ℕ):ℝ)
    norm_num [pt10,PosRat.val]
  apply edge10.paid (c:=33248528603244816589) (u:=y9.val) (by norm_num) pt10.pos _ _
    y9.pos.le _ sign9
  · norm_num [pt9,pt10,PosRat.val]
  · norm_num [pt10,PosRat.val]
  · rw [he]
    exact Caps51.ok126

def fees8 : Fees := fees9
theorem edge8 : Covered 51 22 (residual approx) pt8.val (amount fees8) :=
  edge9.free sign8

def fees7 : Fees := (1339263730896730201, y7) :: fees8
theorem edge7 : Covered 51 22 (residual approx) pt7.val (amount fees7) :=
  by
  have he : (1:ℝ)-22/(2*pt8.val) = Caps51.f101.s.val := by
    change _ = ((145:ℕ):ℝ) / ((189:ℕ):ℝ)
    norm_num [pt8,PosRat.val]
  apply edge8.paid (c:=1339263730896730201) (u:=y7.val) (by norm_num) pt8.pos _ _
    y7.pos.le _ sign7
  · norm_num [pt7,pt8,PosRat.val]
  · norm_num [pt8,PosRat.val]
  · rw [he]
    exact Caps51.ok101

def fees6 : Fees := fees7
theorem edge6 : Covered 51 22 (residual approx) pt6.val (amount fees6) :=
  edge7.free sign6

def fees5 : Fees := (39264473206839629, y5) :: fees6
theorem edge5 : Covered 51 22 (residual approx) pt5.val (amount fees5) :=
  by
  have he : (1:ℝ)-22/(2*pt6.val) = Caps51.f77.s.val := by
    change _ = ((11:ℕ):ℝ) / ((15:ℕ):ℝ)
    norm_num [pt6,PosRat.val]
  apply edge6.paid (c:=39264473206839629) (u:=y5.val) (by norm_num) pt6.pos _ _
    y5.pos.le _ sign5
  · norm_num [pt5,pt6,PosRat.val]
  · norm_num [pt6,PosRat.val]
  · rw [he]
    exact Caps51.ok77

def fees4 : Fees := (33742320257620199, y4) :: fees5
theorem edge4 : Covered 51 22 (residual approx) pt4.val (amount fees4) :=
  by
  have he : (1:ℝ)-22/(2*pt5.val) = Caps51.f76.s.val := by
    change _ = ((30:ℕ):ℝ) / ((41:ℕ):ℝ)
    norm_num [pt5,PosRat.val]
  apply edge5.paid (c:=33742320257620199) (u:=y4.val) (by norm_num) pt5.pos _ _
    y4.pos.le _ sign4
  · norm_num [pt4,pt5,PosRat.val]
  · norm_num [pt5,PosRat.val]
  · rw [he]
    exact Caps51.ok76

def fees3 : Fees := fees4
theorem edge3 : Covered 51 22 (residual approx) pt3.val (amount fees3) :=
  edge4.free sign3

def fees2 : Fees := (548883538918560, y2) :: fees3
theorem edge2 : Covered 51 22 (residual approx) pt2.val (amount fees2) :=
  by
  have he : (1:ℝ)-22/(2*pt3.val) = Caps51.f52.s.val := by
    change _ = ((24:ℕ):ℝ) / ((35:ℕ):ℝ)
    norm_num [pt3,PosRat.val]
  apply edge3.paid (c:=548883538918560) (u:=y2.val) (by norm_num) pt3.pos _ _
    y2.pos.le _ sign2
  · norm_num [pt2,pt3,PosRat.val]
  · norm_num [pt3,PosRat.val]
  · rw [he]
    exact Caps51.ok52

def fees1 : Fees := fees2
theorem edge1 : Covered 51 22 (residual approx) pt1.val (amount fees1) :=
  edge2.free sign1

def fees0 : Fees := fees1
theorem edge0 : Covered 51 22 (residual approx) pt0.val (amount fees0) :=
  edge1.free sign0

theorem exact_total : amount fees0 = budget.val :=
  exact_fee _ _ (by decide +kernel)

theorem allowance : Covered 51 22 (residual approx) 22 budget.val := by
  have h := edge0
  rw [exact_total,show pt0.val = 22 by norm_num [pt0,PosRat.val]] at h
  exact h

#print axioms exact_total
#print axioms allowance

end
end PackingStudy.Shell51
