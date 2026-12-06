// Exact rational SU(2) character part of the whole-column mixing proof.
let count=0;const ck=b=>{if(!b)throw Error(count);count++};
function abs(x){return x<0n?-x:x}
for(let d=2n;d<=42n;d++)for(let a=1n;2n*a<=d;a++){
 const b=d*d+a*a,c=d*d-a*a; // cos(2 arctan(a/d))=c/b≥3/5.
 ck(2n*c>=b);
 let p=1n,r=2n*c; const b2=b*b; // U_j(c/b) has denominator b^j.
 for(let j=1n;j<=80n;j++){
  ck(abs(r)*b<= (j+1n)*c*(b**j));
  const s=2n*c*r-b2*p;p=r;r=s;
 }
}
console.log(count+' exact rational checks passed');
