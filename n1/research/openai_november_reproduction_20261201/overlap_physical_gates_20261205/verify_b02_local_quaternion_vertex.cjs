// Exact rank check for the four real target coordinates of actual seed local vertex.
const mul=(a,b)=>[
 a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3],
 a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],
 a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1],
 a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0]];
const cj=a=>a.map((x,j)=>j?-x:x);
const unit=j=>Array.from({length:4},(_,i)=>+(j===i));
const U=[[8,0,0,0],[0,-8,0,0],[0,0,0,-1]], W=[[8,0,0,0],[0,-8,0,0],[0,0,0,1]];
const T=A=>A[0].map((_,i)=>A.map(r=>r[i]));
const det=A=>{let z=0n;const n=A.length;function f(i,used,v,sg){
 if(i===n){z+=v*sg;return;}
 for(let j=0;j<n;j++)if(!(used&(1<<j))){let x=used>>(j+1),s=sg;while(x){x&=x-1;s=-s;}f(i+1,used|(1<<j),v*BigInt(A[i][j]),s);}
 }f(0,0,1n,1n);return z;};
const columns=[];
for(const [i,j,k] of [[0,1,2],[1,2,0],[2,0,1]])for(let a=0;a<4;a++){
 const x=mul(mul(cj(U[i]),unit(a)),W[j]), y=mul(mul(cj(U[j]),unit(a)),W[i]);
 columns.push({k,a,v:x.map((z,l)=>z-y[l])});
}
let n=0, best=0n, chosen=[];
for(let a=0;a<12;a++)for(let b=a+1;b<12;b++)for(let c=b+1;c<12;c++)for(let d=c+1;d<12;d++){
 const ids=[a,b,c,d],D=det(T(ids.map(i=>columns[i].v))),r=D<0n?-D:D;n++;
 if(r>best){best=r;chosen=ids.map(i=>[columns[i].k,columns[i].a]);}
}
if(!best)throw Error("rank < 4");
for(const a of [U,W])for(let i=0;i<3;i++)for(let j=0;j<3;j++){
 const z=mul(cj(a[i]),a[j])[0],q=i===j?(i===2?1:64):0;
 if(z!==q)throw Error("wrong rank-three real color Gram");n++;
}
console.log(n+" exact seed color-Gram and local star minor checks; max absolute minor "+best+" axes "+JSON.stringify(chosen));