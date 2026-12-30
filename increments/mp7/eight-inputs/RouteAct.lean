import RouteScan

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile

def pathPerm0 : Perm where
  toFun := ![0,1,2,3,4,5,6,7]
  invFun := ![0,1,2,3,4,5,6,7]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def pathPerm1 : Perm where
  toFun := ![1,0,2,4,3,6,5,7]
  invFun := ![1,0,2,4,3,6,5,7]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def pathPerm2 : Perm where
  toFun := ![0,1,2,5,6,3,4,7]
  invFun := ![0,1,2,5,6,3,4,7]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def pathPerm3 : Perm where
  toFun := ![1,0,2,6,5,4,3,7]
  invFun := ![1,0,2,6,5,4,3,7]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def pathAction : Action
  | 0 => pathPerm0
  | 1 => pathPerm1
  | 2 => pathPerm2
  | 3 => pathPerm3
  | _ => Equiv.refl _

def matchingPerm0 : Perm where
  toFun := ![0,1,2,3,4,5,6,7]
  invFun := ![0,1,2,3,4,5,6,7]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def matchingPerm1 : Perm where
  toFun := ![1,0,2,4,3,5,7,6]
  invFun := ![1,0,2,4,3,5,7,6]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def matchingPerm2 : Perm where
  toFun := ![3,4,5,0,1,2,6,7]
  invFun := ![3,4,5,0,1,2,6,7]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def matchingPerm3 : Perm where
  toFun := ![4,3,5,1,0,2,7,6]
  invFun := ![4,3,5,1,0,2,7,6]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def matchingPerm4 : Perm where
  toFun := ![0,3,6,1,4,7,2,5]
  invFun := ![0,3,6,1,4,7,2,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def matchingPerm5 : Perm where
  toFun := ![1,4,7,0,3,6,2,5]
  invFun := ![3,0,6,4,1,7,5,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def matchingPerm6 : Perm where
  toFun := ![3,0,6,4,1,7,5,2]
  invFun := ![1,4,7,0,3,6,2,5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def matchingPerm7 : Perm where
  toFun := ![4,1,7,3,0,6,5,2]
  invFun := ![4,1,7,3,0,6,5,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def matchingAction : Action
  | 0 => matchingPerm0
  | 1 => matchingPerm1
  | 2 => matchingPerm2
  | 3 => matchingPerm3
  | 4 => matchingPerm4
  | 5 => matchingPerm5
  | 6 => matchingPerm6
  | 7 => matchingPerm7
  | _ => Equiv.refl _

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
