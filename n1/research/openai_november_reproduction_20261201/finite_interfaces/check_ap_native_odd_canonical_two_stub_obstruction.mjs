import assert from "node:assert/strict";
const p=1013,mod=x=>((x%p)+p)%p;
function pow(x,k){let y=1;while(k){if(k%2)y=mod(y*x);x=mod(x*x);k=Math.floor(k/2);}return y;}
function inv(x){assert.notEqual(mod(x),0);return pow(mod(x),p-2);}
const I=[1,0,0,0], QI=[0,1,0,0],QJ=[0,0,1,0],QK=[0,0,0,1], Id=I.slice(1).map((_,a)=>I.slice(1).map((_,b)=>+(a===b)));
const cj=q=>[q[0],...q.slice(1).map(x=>mod(-x))];
function qm(u,v){const [a,b,c,d]=u,[e,f,g,h]=v;return [a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e].map(mod)}
const adj=q=>[QI,QJ,QK].map((_,a)=>[QI,QJ,QK].map(v=>qm(qm(q,v),cj(q))[a+1]));
let tests=0;const ok=b=>{assert.ok(b);tests++};
const e=(a,b)=>{assert.equal(a,b);tests++};
const ne=(a,b)=>{assert.notEqual(a,b);tests++};
for(const u of [I,QI,QJ,QK])for(const v of [I,QI,QJ,QK]){
 const Au=adj(u),Av=adj(v);
 for(let a=0;a<3;a++)for(let b=0;b<3;b++){
 e(Au[a][b],a===b?Au[a][a]:0);e(mod(Au[a][a]*Av[a][b]),mod(Av[a][b]*Au[b][b]));
 }
}
e(qm(qm(qm(QI,QJ),cj(QI)),cj(QJ))[0],p-1);
function dense(m){const n=m.length; const a=m.map((row,i)=>row.concat(row.map((_,j)=>+(i===j))));
 for(let j=0;j<n;j++){let k=j;while(k<n&&a[k][j]===0)k++;assert.ok(k<n);[a[j],a[k]]=[a[k],a[j]];
 const di=inv(a[j][j]);for(let l=j;l<2*n;l++)a[j][l]=mod(a[j][l]*di);
 for(let i=0;i<n;i++)if(i!==j&&a[i][j]){const z=a[i][j];for(let l=j;l<2*n;l++)a[i][l]=mod(a[i][l]-z*a[j][l]);}}
 return a.map(row=>row.slice(n));
}

const j=45; ok(mod(j*j)===p-1);
const X=3,n=X*3,half=inv(2), h=2*n;
const id=n=>Array.from({length:n},(_,a)=>Array.from({length:n},(_,b)=>+(a===b)));
const zero=n=>id(n).map(r=>r.map(()=>0));
const tr=m=>m.map((_,i)=>m.map(r=>r[i]));
const mm=(a,b)=>{const z=zero(a.length);for(let i=0;i<a.length;i++)for(let k=0;k<a.length;k++)if(a[i][k])for(let l=0;l<a.length;l++)z[i][l]=mod(z[i][l]+a[i][k]*b[k][l]);return z};
const pp=(a,b)=>a.map((r,i)=>r.map((x,k)=>mod(x+b[i][k])));
const mmC=(a,c)=>a.map(r=>r.map(x=>mod(x*c)));
function S(q){
 const T=zero(n);for(let x=0;x<X;x++){const A=adj(q[x]);for(let i=0;i<3;i++)for(let k=0;k<3;k++)T[3*x+i][3*((x+1)%X)+k]=A[i][k];}
 const TT=tr(T), b=pp(mmC(id(n),2),mmC(pp(T,TT),-half)), B=tr(dense(b));
 const p0=mmC(pp(T,mmC(TT,-1)),half), P=mmC(p0,j), PH=mmC(tr(p0),-j);
 const L=id(h),LH=id(h),D=zero(h);
 for(let i=0;i<n;i++)for(let k=0;k<n;k++){L[i+n][k]=P[i][k];LH[i][k+n]=PH[i][k];D[i][k]=b[i][k];D[i+n][k+n]=B[i][k];}
 const H=mm(mm(LH,D),L), J=zero(h);
 for(let i=0;i<n;i++){J[i][n+i]=1;J[n+i][i]=1;}
 const chk=mm(mm(tr(H),J),H);
 for(let i=0;i<h;i++)for(let k=0;k<h;k++)e(chk[i][k],J[i][k]);
 return H;
}
function til(t,u){const B=inv(1+t*t+u*u);return [0,mod((1-t*t-u*u)*B),mod(2*t*B),mod(2*u*B)];}
const F=S([I,I,I]);
const shift=a=>(a+n)%h;
function pair(A,r,s){let c=0;for(const i of r)for(const k of s)c=mod(c+A[shift(i)][k]);return c;}

let root=0;for(let z=1;z<p;z++)if(mod(z*z*5)===26)root=z;
if(!root)throw Error('sqrt 26/5 absent');
const Fhalf=zero(h);
for(let a=0;a<h;a++)for(let b=0;b<h;b++){
 let qa=a%n,qb=b%n; const p0=(a<n)===(b<n)&&qa%3===qb%3?inv(3):0;
 Fhalf[a][b]=mod(p0+inv(root)*(F[a][b]+ +(a===b)-2*p0));
}
for(let a=0;a<h;a++)for(let b=0;b<h;b++)e(mm(Fhalf,Fhalf)[a][b],F[a][b]);
const FhInv=dense(Fhalf);
function test(active){
 const Fs=[F,F,active,active,F,F,F,F,active,active,F,F];
 const at=t=>{let M=id(h);for(let k=0;k<Fs.length;k++)M=mm(Fs[(k+t)%Fs.length],M);return dense(pp(id(h),mm(mm(Fhalf,M),FhInv)));};
 const tapes={};const out=[];for(let t of [0,1,10,11])for(let x=0;x<X;x++){
 const A=at(t), rows=Id.map((_,i)=>[3*x+i,n+3*x+i]); const o=[pair(A,rows[1],rows[2]),mod(-pair(A,rows[0],rows[2])),pair(A,rows[0],rows[1])];
 for(let a=0;a<3;a++)for(let b=0;b<3;b++)e(mod(pair(A,rows[a],rows[b])+pair(A,rows[b],rows[a])),a===b?2:0);
 tapes[[t,x]]=o;if(o.some(Boolean))out.push([t,x,o]);
 }
 const u=1,v=10;let A=Fhalf;for(let k=u+1;k<v;k++)A=mm(Fs[k],A);A=mm(Fhalf,A);const ai=dense(A),As=at(u),At=at(v);
 const c1=at(u),rows=Id.map((_,i)=>[i,n+i]);
 function cross(i,k){let z=0;for(let t=0;t<h;t++)for(const x of rows[i])for(const y of rows[k])z=mod(z+ai[t][x]*c1[shift(t)][y]);return z;}
 let one=0;for(let i=0;i<3;i++)for(let k=0;k<3;k++)one=mod(one+tapes[[v,0]][i]*cross(i,k)*tapes[[u,0]][k]);
 return {out,one};
}
const d0=test(S([QI,QJ,I]));e(d0.out.length,0);e(d0.one,0);
const Aq=adj(til(2,1)),Bq=adj(QJ);
ok(Aq.some((r,i)=>r.some((_,j)=>mod(r.reduce((z,x,k)=>z+x*Bq[k][j],0)-Bq[i].reduce((z,x,k)=>z+x*Aq[k][j],0))!==0)));
const tilted=test(S([til(2,1),QJ,I]));
ok(tilted.out.length>0);ne(tilted.one,0);
console.log({tests,root,tilted});
