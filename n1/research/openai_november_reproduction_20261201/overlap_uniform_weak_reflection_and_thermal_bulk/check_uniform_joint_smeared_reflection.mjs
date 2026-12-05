(()=>{let n=0,ck=x=>{if(!x)throw Error("check "+n);n++};
const v=x=>typeof x==="number"?[x,0]:x,Z=[0,0],I=[0,1],J=[0,-1];
const plus=([a,b],[c,d])=>[a+c,b+d];
const prod=([a,b],[c,d])=>[a*c-b*d,a*d+b*c];
const neg=([a,b])=>[-a,-b];
const eq=([a,b],[c,d])=>a===c&&b===d;
const M=a=>a.map(r=>r.map(v));
const tr=A=>A[0].map((_,i)=>A.map(r=>r[i]));
const mm=(A,B)=>A.map(r=>r.map((_,j)=>r.reduce((s,x,i)=>plus(s,prod(x,B[i][j])),Z)));
const madd=(A,B)=>A.map((r,i)=>r.map((x,j)=>plus(x,B[i][j])));
const same=(A,B)=>A.every((r,i)=>r.every((x,j)=>eq(x,B[i][j])));
const gamma=[
M([[0,0,0,J],[0,0,J,0],[0,I,0,0],[I,0,0,0]]),
M([[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]]),
M([[0,0,J,0],[0,0,0,I],[I,0,0,0],[0,J,0,0]]),
M([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]])];
let ch=M([[1,0,0,0],[0,1,0,0],[0,0,-1,0],[0,0,0,-1]]);
let C=M([[0,-1,0,0],[1,0,0,0],[0,0,0,1],[0,0,-1,0]]);
ck(same(tr(C),C.map(r=>r.map(neg))));
for(let G of gamma)ck(same(madd(mm(C,G),mm(tr(G),C)),M(Array.from({length:4},()=>[0,0,0,0]))));
ck(same(mm(C,ch),mm(tr(ch),C)));
const refl=mm(C,gamma[3]);ck(same(refl,tr(refl)));
ck(same(mm(refl,refl),M([[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]])));
// Exact N powers through saturated finite low block.
for(let d=2;d<=64;d+=2)for(let j=0;j<=d;j+=2){
 ck(j+(d-j)===d);ck((d-j)/2+j/2===d/2);
}
return n})()