// Native fifth-link adjoint minors, averaged without angular node solves.
const P=1009,mod=x=>((x%P)+P)%P;
const pow=(a,n)=>{a=mod(a);let z=1;for(;n;n>>=1,a=mod(a*a))if(n&1)z=mod(z*a);return z;}, div=(a,b)=>mod(a*pow(b,P-2)), sum=a=>mod(a.reduce((u,v)=>u+v,0));
const ci=[0,1,2], s0=[[],[0],[1],[2],[0,1],[0,2],[1,2]], vv=(i,j)=>ci.map(k=>+(k===i)+ +(k===j)), ee=i=>ci.map(k=>+(k===i));
const paired=s0.flatMap(S=>s0.filter(K=>K.length===S.length).map(K=>[K,S]));
function terms(K,S,dir){
 const n=K.length;
 if(!n)return [[1,0,0,[0,0,0]]];
 if(n===2){const i=3-K[0]-K[1],j=3-S[0]-S[1];return [[4*(-1)**(i+j),0,0,vv(i,j)]];}
 const i=K[0],j=S[0], z=[[2,0,0,vv(i,j)]];
 if(i===j)z.push([-2,0,1,[0,0,0]]);
 else {const k=3-i-j;z.push([2*dir*(i===(k+2)%3?1:-1),1,0,ee(k)]);}
 return z;
}
function moment(e){
 if(e.some(k=>k%2))return 0;
 const n=e.reduce((x,y)=>x+y,0);
 if(!n)return 1;if(n===2)return div(1,3);
 if(n===4)return div(e.includes(4)?3:1,15);
 throw Error("sphere degree appeared above four");
}
function axisWeight(K,S,L,T,rad){
 let a=0;
 for(const [x,b,r,e] of terms(K,S,1))for(const [y,c,s,f] of terms(L,T,-1)){
  const g=e.map((x,i)=>x+f[i]),m=moment(g);if(!m)continue;
  const d=r+s+g.reduce((x,y)=>x+y,0)/2;
  if((b+c)%2||d+(b+c)/2>2)throw Error("incorrect radial degree");
  a=mod(a+x*y*m*(b+c===2?rad[d]-rad[d+1]:rad[d]));
 }
 return a;
}
function det(A){let a=A.map(x=>x.slice()),s=1;for(let j=0;j<a.length;j++){const k=a.findIndex((r,i)=>i>=j&&mod(r[j]));if(k<0)return 0;if(k!==j){[a[k],a[j]]=[a[j],a[k]];s=-s;}const d=a[j][j];s=mod(s*d);for(let k=j+1;k<a.length;k++){const q=div(a[k][j],d);for(let l=j+1;l<a.length;l++)a[k][l]=mod(a[k][l]-q*a[j][l]);}}return mod(s);}
function quaternionG(b,v,dir){const x=sum(v.map(t=>t*t));return ci.map(i=>ci.map(j=>sum(terms([i],[j],dir).map(([c,k,l,e])=>c*pow(b,k)*pow(x,l)*e.reduce((z,n,h)=>mod(z*pow(v[h],n)),1)))));}
const root=Array.from({length:P},(_,i)=>i).find(i=>mod(i*i)===3),r3=div(1,root);
const ns=[...Array.from({length:6},(_,i)=>({n:ci.map(j=>j===i>>1?(-1)**i:0),w:div(1,15)})),...Array.from({length:8},(_,i)=>({n:ci.map(j=>i>>j&1?r3:-r3),w:div(3,40)}))];
const ir=Array.from({length:6},(_,i)=>i);let tests=0,seed=92;const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%P;};
function ck(a,b,label){if(mod(a-b))throw Error(label+" "+a+" vs "+b);tests++;}
const table=(rad)=>paired.flatMap(([K,S])=>paired.map(([L,T])=>({k:K.concat(L.map(j=>j+3)),s:S.concat(T.map(j=>j+3)),w:axisWeight(K,S,L,T,rad)}))).filter(x=>x.w);
const samples=[[div(3,5),div(4,5),div(3,7)],[div(4,5),div(3,5),div(4,7)]];
const rad=[1, ...[1,2].map(k=>sum(samples.map(([b,r,w])=>w*pow(r,2*k))))];
const instances=samples.flatMap(([b,r,a])=>ns.map(({n,w})=>{
 const v=n.map(z=>mod(r*z)), l=quaternionG(b,v,1),m=quaternionG(b,v,-1);
 return {G:ir.map(i=>ir.map(j=>i<3&&j<3?l[i][j]:i>=3&&j>=3?m[i-3][j-3]:0)),w:mod(a*w)};
}));
function expand(A,Y,H,c){
 return sum(table(rad).map(({s,k,w})=>w*det(s.map(i=>k.map(j=>A[i][j]).concat(Y[i])).concat([k.map(j=>H[j]).concat(c)]))));
}
for(let j=0;j<72;j++){
 const A=ir.map(()=>ir.map(rnd)),Y=ir.map(rnd),H=ir.map(rnd),c=rnd();
 const va=sum(instances.map(({G,w})=>{const B=A.map((a,i)=>ir.map(j=>mod(+(i===j)+sum(ir.map(k=>a[k]*G[k][j])))).concat(Y[i]));B.push(ir.map(j=>sum(ir.map(k=>H[k]*G[k][j]))).concat(c));return w*det(B);}));
 ck(va,expand(A,Y,H,c),"native border");
}
for(const [K,S] of paired)for(const [L,T] of paired){
 const k=K.concat(L.map(j=>j+3)),s=S.concat(T.map(j=>j+3));
 const va=sum(instances.map(({G,w})=>w*det(k.map(i=>s.map(j=>G[i][j])))));
 ck(va,axisWeight(K,S,L,T,rad),"axis moment");
}
console.log({tests,active:table(rad).length,candidate:paired.length**2,prime:P});
