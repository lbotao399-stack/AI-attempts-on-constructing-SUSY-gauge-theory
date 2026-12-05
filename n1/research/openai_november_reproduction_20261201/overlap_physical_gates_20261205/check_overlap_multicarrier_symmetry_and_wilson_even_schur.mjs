let n=0;
const sum=a=>a.reduce((a,b)=>a+b,0), dot=(a,b)=>sum(a.map((v,i)=>v*b[i]));
function profile(L,a,b){const z=Array(L).fill(null); for(let t=0;t<Math.floor(L/4)+1;t++){let w=a+b*t;let s=[t,(L-t)%L,(t+L/2)%L,(L/2-t+L)%L]; for(let k=0;k<4;k++){let val=k<2?w:-w;if(z[s[k]]!==null&&z[s[k]]!==val){z[s[k]]=0;}else z[s[k]]=val;}}return z;}
function invPlus(f){let L=f.length, v=[0]; for(let t=1;t<L;t++)v.push(v[t-1]+f[t]);if(v[0]-v[L-1]!==f[0])throw Error("not mean zero");let a=sum(v);return v.map(x=>L*x-a);}
const A=(a,b)=>a.map((r,i)=>r.map((v,j)=>v+b[i][j])),sc=(a,x)=>a.map(r=>r.map(v=>v*x)),tr=a=>a[0].map((v,i)=>a.map(r=>r[i]));
const eq=(a,b)=>a.every((r,i)=>r.every((v,j)=>v===b[i][j]));
const mm=(a,b)=>a.map(r=>tr(b).map(c=>dot(r,c)));
function kron(a,b){return a.flatMap(row=>b.map(rr=>row.flatMap(v=>rr.map(w=>v*w))));}
const Z=[[1,0],[0,-1]],X=[[0,1],[1,0]],J=[[0,1],[-1,0]],I=[[1,0],[0,1]],g4=kron(Z,I),g1=kron(X,X),g2=kron(X,Z),G=kron(X,J),V2=mm(G,g4);
const Cd=(u,v,w)=>[[0,-w,v],[w,0,-u],[-v,u,0]];
for(const L of [6,8,10,14,16])for(let a=-6;a<=6;a++)for(let b=-6;b<=6;b++){
 const f=profile(L,a,b),h=profile(L,b+2,a-1);
 if(f.some((x,t)=>x!==f[(L-t)%L]||x!==-f[(t+L/2)%L]))throw Error("parity f");
 if(h.some((x,t)=>x!==h[(L-t)%L]||x!==-h[(t+L/2)%L]))throw Error("parity h");
 if(2*dot(f,invPlus(h))!==L*dot(f,h))throw Error("exact Wilson cot cancellation");
 const J1=Cd(a,b,2),J2=Cd(b,3,a);let W=f.map((u,t)=>A(sc(mm(J1,J1),u*u),sc(mm(J2,J2),h[t]*h[t]))),K=f.map((u,t)=>A(kron(g1,sc(J1,u)),kron(g2,sc(J2,h[t]))));
 for(let t=0;t<L;t++){
 const P=kron(g4,[[1,0,0],[0,1,0],[0,0,1]]),R=kron(V2,[[1,0,0],[0,1,0],[0,0,1]]);
 if(!eq(W[t],W[(t+L/2)%L])||!eq(mm(P,K[t]),mm(K[(t+L/2)%L],P))||!eq(mm(R,K[t]),mm(K[(L-t)%L],R)))throw Error("two native donor symmetries");
 n++;
 }
}
console.log(n+" exact native folded parity/Wilson inverse tests");
