// Modular exact replay of the ordered noncommuting four-corner PV identity.
const P=1009;
const mod=x=>(x%P+P)%P, add=(A,B)=>A.map((x,i)=>mod(x+B[i])),sub=(A,B)=>A.map((x,i)=>mod(x-B[i]));
const mul=(A,B)=>[A[0]*B[0]+A[1]*B[2],A[0]*B[1]+A[1]*B[3],A[2]*B[0]+A[3]*B[2],A[2]*B[1]+A[3]*B[3]].map(mod);
function pow(a,n){let r=1;while(n){if(n&1)r=mod(r*a);a=mod(a*a);n>>=1}return r;}
function inv(A){const d=mod(A[0]*A[3]-A[1]*A[2]);if(!d)return null;return [A[3],-A[1],-A[2],A[0]].map(x=>mod(x*pow(d,P-2)));}
let tests=0;const ck=b=>{if(!b)throw Error(tests);tests++};
for(let k=0;k<3500;k++){
 const X=[4+k%97,k*k%31,5*k%53,7+k%37],A=[3,9,k%7,11],B=[k%13,5,8,3];
 const Q=k%2?[0,0,0,0]:[1+k%19,1,3,7],Z=[X,add(X,A),add(X,B),add(add(add(X,A),B),Q)];
 const [g00,g10,g01,g11]=Z.map(inv);if(!g00||!g10||!g01||!g11)continue;
 const L0=A,L1=add(A,Q),Y0=B,Y1=add(B,Q);
 const rhs=mul(mul(g00,sub(sub(Q,mul(mul(Y0,g01),L1)),mul(mul(L0,g10),Y1))),g11);
 const lhs=sub(add(g10,g01),add(g11,g00));ck(lhs.every((v,i)=>v===rhs[i]));
 const a0=k%5,a1=(3*k+1)%13,b0=k%11,b1=(7*k+1)%17;
 ck(a1*b1-a1*b0-a0*b1+a0*b0===(a1-a0)*(b1-b0));
}
console.log(tests+' exact ordered-PV and four-pin complement checks');
