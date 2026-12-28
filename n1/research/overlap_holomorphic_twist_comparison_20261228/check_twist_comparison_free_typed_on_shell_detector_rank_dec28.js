// Exact integer free on-shell amplitudes for the typed comparison chambers.
const B=(x,y)=>x[0]*y[1]-x[1]*y[0];
function t1(a,b,c){
  return a[0]*b[0]*b[0]*B(a,b)*B(b,c)
        -b[0]*a[0]*a[0]*B(b,a)*B(a,c);
}
function t2(a,b,c){
  return b[0]*b[0]*c[0]*B(b,c)**2n
        -a[0]*a[0]*c[0]*B(a,c)**2n;
}
function t(a,b,c){
  return 2n*(b[0]*c[0]*B(b,c)+c[0]*a[0]*B(c,a)+a[0]*b[0]*B(a,b));
}
const a=[1n,0n], b=[1n,1n], c1=[1n,0n], c2=[2n,3n];
const M=[[t1(a,b,c1),t2(a,b,c1)],[t1(a,b,c2),t2(a,b,c2)]];
const det=M[0][0]*M[1][1]-M[0][1]*M[1][0];
if(det===0n||t(a,b,c2)===0n) throw Error("rank failure");
for(const c of [c1,c2]){
 if(t1(b,a,c)!==-t1(a,b,c)||t2(b,a,c)!==-t2(a,b,c))throw Error("boson exchange sign");
}
if(t(b,a,c2)!==-t(a,b,c2))throw Error("three-b exchange sign");
console.log("PASS", M.map(r=>r.map(String)), "det",String(det),"T",String(t(a,b,c2)));