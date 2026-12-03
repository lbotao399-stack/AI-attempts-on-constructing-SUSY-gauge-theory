const kron=(A,B)=>A.flatMap(r=>B.map(s=>r.flatMap(v=>s.map(w=>v*w))));
const X=[[0,1],[1,0]],Z=[[1,0],[0,-1]],I=[[1,0],[0,1]];
const gamma=[kron(kron(X,I),I),kron(kron(Z,X),I),kron(kron(Z,Z),X),kron(kron(Z,Z),Z)];
const L=3,sites=[];for(let a=0;a<L;a++)for(let b=0;b<L;b++)for(let c=0;c<L;c++)for(let d=0;d<L;d++)sites.push([a,b,c,d]);
const sid=x=>((x[0]*L+x[1])*L+x[2])*L+x[3],n=8*sites.length,index=(x,i)=>8*sid(x)+i;
let rows=Array.from({length:n},()=>[]);
for(const x of sites)for(let i=0;i<8;i++){
 let r=rows[index(x,i)];r.push([index(x,i),8]);
 for(let mu=0;mu<4;mu++)for(let s of [-1,1]){let y=x.slice();y[mu]+=s;if(y[mu]<0||y[mu]>=L)continue;for(let j=0;j<8;j++){let v=-(i===j?1:0)+s*gamma[mu][i][j];if(v)r.push([index(y,j),v]);}}
}
const mv=(v,tr=false)=>{let w=new Float64Array(n);if(tr){for(let i=0;i<n;i++)for(const [j,a]of rows[i])w[j]+=a*v[i]}else for(let i=0;i<n;i++)for(const [j,a]of rows[i])w[i]+=a*v[j];return w};
const dot=(u,v)=>u.reduce((s,x,i)=>s+x*v[i],0);
function solve(i){let b=new Float64Array(n);b[i]=2;let r=mv(b,true),p=r.slice(),x=new Float64Array(n),rr=dot(r,r);for(let k=0;k<500;k++){let hp=mv(mv(p),true),alpha=rr/dot(p,hp);for(let j=0;j<n;j++){x[j]+=alpha*p[j];r[j]-=alpha*hp[j]}let next=dot(r,r);if(next<1e-26)break;let beta=next/rr;for(let j=0;j<n;j++)p[j]=r[j]+beta*p[j];rr=next}return x}
const P=[[1,0,1,1],[2,0,1,1],[2,1,1,1]],Q=P.map(([a,b,c,d])=>[b,a,c,d]),weights=[1n,-13n,1n],B=1000000000000000n;
let cols=new Map(),R=0n;
const abs=x=>x<0n?-x:x;
for(let x of [...P,...Q])for(let i=0;i<8;i++){
 const k=index(x,i),v=solve(k),w=Array.from(v,t=>BigInt(Math.round(t*Number(B))));cols.set(k,w);
 let r=0n;
 for(let j=0;j<n;j++){let t=rows[j].reduce((s,[k,a])=>s+BigInt(a)*w[k],0n)-(j===k?2n*B:0n);r+=abs(t)}
 if(r>R)R=r;
}
let Knum=Q.map(x=>P.map(y=>{let z=0n;for(let i=0;i<8;i++)for(let j=0;j<8;j++)z-=cols.get(index(y,j))[index(x,i)]*cols.get(index(x,i))[index(y,j)];return z}));
let qnum=Knum.reduce((s,row,i)=>s+row.reduce((t,v,j)=>t+v*weights[i]*weights[j],0n),0n);
const exactErrorNum=21600n*B*R;
if(!(R<2n*B/10000000000n&&qnum+exactErrorNum<-(4n*B*B/1000000n)))throw Error("no certified negative");
console.log(JSON.stringify({R:String(R),qnum:String(qnum),errorNum:String(exactErrorNum),den:String(4n*B*B),qApprox:Number(qnum)/Number(4n*B*B),Knum:Knum.map(r=>r.map(String))}));
