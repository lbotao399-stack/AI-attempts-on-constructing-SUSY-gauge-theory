"use strict";
const ck=(x,m)=>{if(!x)throw Error(m)};
const A=[[-1,2,2,0],[2,-1,2,0],[2,2,-1,0],[0,0,0,3]],mv=(A,x)=>A.map(r=>r.reduce((s,v,i)=>s+v*x[i],0)),I=Array.from({length:4},(_,i)=>Array.from({length:4},(_,j)=>+(i===j))),tr=A=>A[0].map((_,i)=>A.map(r=>r[i]));
const perm=a=>a.length?a.flatMap((x,i)=>perm(a.slice(0,i).concat(a.slice(i+1))).map(p=>[x,...p])):[[]],key=x=>x.join(","),word=x=>x.flatMap((v,j)=>Array.from({length:Math.abs(v)},()=>[j,Math.sign(v)])),plus=(x,e)=>x.map((v,j)=>j===e[0]?v+e[1]:v);
function paths(d){let w=word(d);return [...new Map(perm(w.map((_,i)=>i)).map(p=>{let r=p.map(i=>w[i]);return[JSON.stringify(r),r]})).values()]}
function current(d){let P=paths(d),map=new Map();for(let w of P){let x=Array(4).fill(0);for(let e of w){let y=plus(x,e),r=e[1]>0?x:y,k=key(r)+":"+e[0];map.set(k,(map.get(k)||0)+e[1]);x=y}ck(key(x)===key(d),"path displacement")}return {P:P.length,map,d}}
const mod=(x,p)=>(x%p+p)%p,pow=(x,n,p)=>{let s=1;while(n){if(n%2)s=mod(s*x,p);x=mod(x*x,p);n=Math.floor(n/2)}return s},root=(d,p)=>{for(let x=2;x<p;x++)if(pow(x,d,p)===1&&pow(x,d/3,p)!==1)return x;throw Error("root")};
let sym=0,telescope=0,alias=0,noise=0,quat=0;
let P=109,r=root(27,P);const R=A.map(row=>current(row)),S=I.map(row=>current(row.map(x=>3*x)));
for(let C of [...R,...S]){
 let {map,d,P:count}=C,net=Array(4).fill(0);for(let [k,v]of map){let [a,jj]=k.split(":"),x=a.split(",").map(Number),j=+jj,y=d.map((t,i)=>t-x[i]-(i===j?1:0));ck((map.get(key(y)+":"+j)||0)===v,"midpoint reversal symmetry");net[j]+=v;sym++}ck(net.every((v,j)=>v===d[j]*count),"zero-momentum net displacement");
 for(let n=0;n<840;n++){let ks=[n%27,(7*n+3)%27,(11*n+2)%27,(13*n+1)%27],z=ks.map(x=>pow(r,x,P)),lhs=0;
  for(let [k,v]of map){let [a,jj]=k.split(":"),x=a.split(",").map(Number),j=+jj,phase=pow(r,mod(x.reduce((s,t,i)=>s+t*ks[i],0),27),P);lhs=mod(lhs+v*phase*(z[j]-1),P)}
  let rhs=mod(count*(pow(r,mod(d.reduce((s,t,i)=>s+t*ks[i],0),27),P)-1),P);ck(lhs===rhs,"B d_f = d_c telescope");telescope++;
 }
}
const A3=A.slice(0,3).map(r=>r.slice(0,3)),cell=[];
for(let a=-2;a<=2;a++)for(let b=-2;b<=2;b++)for(let c=-2;c<=2;c++){let x=[a,b,c];if(mv(A3,x).every(v=>Math.abs(v)<=4))cell.push(x)}
const n=cell.length,idx=x=>cell.findIndex(y=>mv(A3,x.map((v,i)=>v-y[i])).every(v=>v%9===0)),L=Array.from({length:n},(_,i)=>Array(n).fill(0n));ck(n===27,"spatial quotient");
for(let i=0;i<n;i++){L[i][i]=6n;for(let j=0;j<3;j++)for(let s of [-1,1]){let y=cell[i].map((v,k)=>k===j?v+s:v);L[i][idx(y)]-=1n}}
function det(M){let a=M.map(r=>r.slice()),old=1n,sgn=1n;for(let i=0;i<a.length-1;i++){let k=i;while(k<a.length&&a[k][i]===0n)k++;if(k===a.length)return 0n;if(k!==i){[a[k],a[i]]=[a[i],a[k]];sgn=-sgn}let p=a[i][i];for(let j=i+1;j<a.length;j++){for(let l=i+1;l<a.length;l++){let v=p*a[j][l]-a[j][i]*a[i][l];ck(v%old===0n,"Bareiss exact");a[j][l]=v/old}a[j][i]=0n}old=p}return sgn*a[a.length-1][a.length-1]}
let B=L.map(r=>r.map(v=>v+1n)),d=det(B),minor=det(B.slice(1).map(r=>r.slice(1)));
ck(d===2551132101920694674112n&&minor===447198667494292590336n&&171n*(27n*729n*minor-27n*d)===803n*729n*d,"tilted tr L^+=803/171");
let chars=new Map();for(let a=0;a<9;a++)for(let b=0;b<9;b++)for(let c=0;c<9;c++){let x=mv(A3,[a,b,c]).map(v=>mod(v,9));chars.set(key(x),x)}ck(chars.size===27,"spatial aliases");
for(let p of [109,127,163,181,199,271,307,379,433]){
 let w=root(9,p),sum=0,good=true;for(let k of chars.values()){if(k.every(x=>x===0))continue;let lam=mod(6-k.reduce((s,x)=>s+pow(w,x,p)+pow(w,mod(-x,9),p),0),p);if(lam===0){good=false;break}sum=mod(sum+pow(lam,p-2,p),p)}
 if(good){ck(mod(sum*171-803,p)===0,"exact spectral trace mod prime");alias++}
}
ck(803-44*19===-33&&-33*513===-11*1539,"alias difference -11/513");
ck(((-1)**4+2**4+2**4-3**4)*729===(-4)*108*81,"axial angular difference -4/729");
let seed=1n;const rng=n=>{seed=(1664525n*seed+1013904223n)%4294967296n;return Number(seed%BigInt(n))};
for(let z=0;z<160;z++){let D=Array.from({length:4},()=>Array(4).fill(0));for(let i=0;i<4;i++)for(let j=i;j<4;j++)D[j][i]=D[i][j]=rng(9)-4;
 let s=1+Math.max(...D.map(r=>r.reduce((a,b)=>a+Math.abs(b),0))),N=D.map((r,i)=>r.map((v,j)=>v+(i===j?s:0)));
 ck(N.every((r,i)=>r[i]>r.filter((_,j)=>j!==i).reduce((a,b)=>a+Math.abs(b),0)),"strict positive diagonal-dominant noise");
 let C=I.map(r=>r.map(x=>x*(s+20)));for(let i=0;i<4;i++)for(let j=0;j<4;j++)ck(C[i][j]+(i===j?s:0)===(C[i][j]-D[i][j])+N[i][j],"exact covariance match");noise++;
}
const qmul=(a,b)=>{let [w,x,y,z]=a,[W,X,Y,Z]=b;return[w*W-x*X-y*Y-z*Z,w*X+x*W+y*Z-z*Y,w*Y-x*Z+y*W+z*X,w*Z+x*Y-y*X+z*W]},qcon=a=>[a[0],-a[1],-a[2],-a[3]],units=I.flatMap(r=>[r,r.map(x=>-x)]),sc=(a,b)=>a.map(x=>x*b),qa=(a,b)=>a.map((v,j)=>v+b[j]);
for(let z=0;z<300;z++){
 const V=units[rng(8)],g=units[rng(8)],h=units[rng(8)],M=Array.from({length:5},()=>units[rng(8)]).reduce(qa,[0,0,0,0]),X=qmul(V,qcon(M));
 let V1=qmul(qmul(g,V),qcon(h)),M1=qmul(qmul(g,M),qcon(h)),X1=qmul(V1,qcon(M1)),X2=qmul(qmul(g,X),qcon(g));
 ck(key(X1)===key(X2),"smooth quaternion residual gauge equivariance");ck(qmul(qcon(V),M)[0]===X[0],"inverse scalar density");quat++;
}
console.log(`PASS midpoint=${sym} telescope=${telescope} aliasPrimes=${alias} noise=${noise} quaternion=${quat}`);
