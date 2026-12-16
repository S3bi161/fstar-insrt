module Main

module I = InsertionSort

//Main module for generating OCaml code. taken from F* documentation https://fstar-lang.org/tutorial/book/part1/part1_execution.html, slightly adapted

//Printing the elements of an integer list, using the FStar.Printf library
let string_of_int_list l =
  Printf.sprintf "[%s]"
    (String.concat "; " (List.Tot.map (Printf.sprintf "%d") l))

//A main program, which sorts a list and prints it before and after
let main () =
  let orig_0 = [42; 17; 256; 94] in
  let sorted_0 = I.insertion_sort ( <= ) orig_0 in
  let sorted_0' = I.insertion_sort ( >= ) orig_0 in
  let msg_0 =
    Printf.sprintf "Original list = %s\nSorted list = %s\n\n"
      (string_of_int_list orig_0)
      (string_of_int_list sorted_0)
  in
  let msg_0' =
    Printf.sprintf "Original list = %s\nSorted list = %s\n\n"
      (string_of_int_list orig_0)
      (string_of_int_list sorted_0')
  in
  FStar.IO.print_string msg_0;
  FStar.IO.print_string msg_0'

//Run main () when the module loads
//#push-options "--warn_error -272"
let _ = main ()
//#pop-options