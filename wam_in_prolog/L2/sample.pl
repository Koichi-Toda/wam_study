% vsearch(p(X,Y) :- q(X,Z),r(Z,Y)).


go(L,Rest) :-
    vlist((p(X,Y) :- q(X,Z),r(Z,Y)),L),
    find_parmanent(L,Rest).

vlist(Head:-(FirstBody,RestBody),[L|L2]):-
    term_variables((Head,FirstBody),L),
    vlist_body(RestBody,L2).
vlist(_Head:-_SingleBody,[]).
vlist_body((A,B),[AL|BL]):-
    term_variables(A,AL),
    vlist_body(B,BL).
vlist_body(LastBody,[L]):-
    term_variables(LastBody,L).

find_parmanent(List,ParmList):-
  flatten(List,Rest_),
  find_dup(Rest_,ParmList).
find_dup([_|[]],[]).
find_dup([X|Z],R):-
  fdup(X,Z,R1),
  find_dup(Z,R2),
  append(R1,R2,R).
fdup(_,[],[]).
fdup(V,[W|_],[V]):-
   V == W. 
fdup(V,[_|Z],R):-
  fdup(V,Z,R).

