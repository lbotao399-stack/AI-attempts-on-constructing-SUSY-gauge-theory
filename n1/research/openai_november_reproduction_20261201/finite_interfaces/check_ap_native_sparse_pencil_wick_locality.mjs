import assert from 'node:assert/strict';

const I = [[1n,0n],[0n,1n]], O = [[0n,0n],[0n,0n]];
const block = (a,b,c,d) => [...a.map((row,i)=>[...row,...b[i]]), ...c.map((row,i)=>[...row,...d[i]])];
const tr = a => a[0].map((_,i)=>a.map(row=>row[i]));
const scale = (a,k) => a.map(row=>row.map(x=>x*k));
const sub = (a,b) => a.map((row,i)=>row.map((x,j)=>x-b[i][j]));
const mul = (a,b) => {const bt=tr(b); return a.map(row=>bt.map(col=>row.reduce((s,x,i)=>s+x*col[i],0n)));};
const abs = x => x<0n?-x:x;
let n=0;
for(let u=2n;u<=5n;u++) for(let v=3n;v<=6n;v++) for(let w=-1n;w<=1n;w++)
for(let p=-2n;p<=2n;p++) for(let q=-2n;q<=2n;q++){
 const B=[[u,w],[w,v]], D=u*v-w*w, adj=[[v,-w],[-w,u]];
 const P=[[p,q],[q+1n,-p-1n]];
 const L=block(I,O,P,I), Li=block(I,O,scale(P,-1n),I);
 const Q=mul(Li,block(I,O,O,tr(B)));
 const dS=mul(mul(tr(L),block(scale(B,D),O,O,tr(adj))),L);
 for(const z of [-3n,0n,1n,7n]){
  const lhs=sub(mul(dS,Q),scale(Q,D*z));
  const rhs=scale(sub(mul(tr(L),block(B,O,O,I)),scale(Q,z)),D);
  assert.deepEqual(lhs,rhs);n++;
 }
}
function tn(a,b,k){
 if(k===0) return 1n;
 let f=1n,g=a;
 for(let j=1;j<k;j++) [f,g]=[g,2n*a*g-b*b*f];
 return g;
}
for(let a=1n;a<=4n;a++) for(let H=a+1n;H<=a+8n;H++){
 const lo=a*a,hi=H*H,b=hi-lo;
 for(let x=lo;x<=hi;x++) for(let k=1;k<=9;k++){
  const den=tn(hi+lo,b,k),res=abs(tn(hi+lo-2n*x,b,k));
  assert(res<=(b**BigInt(k)));
  assert(res*(H+a)**BigInt(k)<=2n*den*(H-a)**BigInt(k));
  n+=2;
 }
}
for(let dn=1n;dn<=11n;dn++) for(let j=0n;j<=130n;j++){
 // d=dn/11, t=j/13. Square the normalized pencil lower estimate.
 const l=(dn*13n)**2n+(j*11n)**2n;
 assert(131n**2n*l >= dn*dn*(130n*13n+j)**2n); n++;
}
for(let c=6n;c<=60n;c++){
 // c/(2 sqrt(1+c^2)) > 2/5, tested by clearing the square root.
 assert(25n*c*c>16n*(1n+c*c)); n++;
}
console.log(n);
