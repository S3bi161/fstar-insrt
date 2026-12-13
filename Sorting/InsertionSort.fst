module InsertionSort


module L = FStar.List.Tot //import list operations


(*
  Any list operation needed for insertion sort implemented by myself, proven correct w.r.t. to reference library operations
*)

//length implementation proven correct w.r.t. FStar.List.Tot.length implementation
let rec length #a (l: list a): n:nat{n = L.length l} =
  match l with
  | [] -> 0
  | hd :: tl -> 1 + length tl

//head exctractor proven correct w.r.t. FStar.List.Tot.hd
let head #a (l: list a{length l >= 1}): res:a{res == L.hd l} =
  match l with
  | hd :: tl -> hd

//tail extractor proven correct w.r.t. FStar.List.Tot.tail
let tail #a (l: list a{length l >= 1}): res:list a{res == L.tail l} =
  match l with
  | hd :: tl -> tl

//list access operation proven correct w.r.t. FStar.List.Tot.index
let rec val_at_index #a (l: list a) (k: nat{k < length l}): res:a{res == L.index l k} =
  match k with
  | 0 -> head l
  | n -> val_at_index (tail l) (n-1)

//recursively count how many times el occurs in l
let rec count (#a:eqtype) (x: a) (l: list a) : res:nat{res = L.count x l} =
  match l with
  | [] -> 0
  | [hd] -> if x = hd then 1 else 0
  | hd :: tl -> if x = hd then 1 + count x tl else count x tl


(*
TODO: Find out why binding .[] operator (named op_String_Access) can't be overloaded to list access this way

unfold let op_String_Access = val_at_index

let test: res:int{res == 1} = (1 :: [1;2]).[0]
*)




(*
  Definition of total orders, to keep sorting as general as possible by parameterizing it with a type + order on it
*)

type binary_rel #a =  a -> a -> bool

let total_order_pred (#a:eqtype) (rel: binary_rel #a) : prop =
  (forall (x: a). rel x x) /\                                   //reflexivity
  (forall (x y: a). rel x y /\ rel y x ==> x = y) /\            //antisymmetry
  (forall (x y z: a). rel x y /\ rel y z ==> rel x z) /\        //transitivity
  (forall (x y: a). rel x y \/ rel y x)                         //totality


type total_order (#a:eqtype) = rels: binary_rel #a{total_order_pred rels}


//define permutation property: l is a permutation of l' if all elements in l occurs exactly as often in l'
let is_permutation (#a:eqtype) (l: list a) (l': list a) : prop =
  forall (x: a). count x l = count x l'


//sortedness property w.r.t. total order param
let rec sorted (#a:eqtype) (order: total_order #a) (l: list a): prop =
  match l with
  | [] -> True
  | head :: tail -> (forall (y: a). count y tail > 0 ==> order head y) /\ sorted order tail       //sidenote: using count > 0 allows smt solver to verify insert easily (as opposed to e.g. L.mem)


//insert x into sorted l such that res is still sorted and contains only elements from l and x
let rec insert (#a:eqtype)  (order: total_order #a) (x:a) (l: list a{sorted order l}): 
      res:list a {sorted order res /\ is_permutation (x :: l) res}
      =
        match l with
        | [] -> [x]
        | head :: tail ->
            if order x head
            then x :: l
            else head :: (insert order x tail)

//insertion sort
let rec insertion_sort (#a:eqtype) (order: total_order #a) (l: list a): res:list a{sorted order res /\ is_permutation l res} =
  match l with
  | [] -> []
  | head :: tail -> insert order head (insertion_sort order tail)
