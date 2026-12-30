// Exact mod-101 rank certificates, i maps to 10. All arithmetic integers <2^53.
const P=101, I=10, mod=x=>((x%P)+P)%P;
const g=[[[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]],
[[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]],
[[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]],
[[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]]];
const seq=n=>Array.from({length:n},(_,i)=>i);
const mat=(n,m,f)=>seq(n).map(i=>seq(m).map(j=>mod(f(i,j))));
const eye=n=>mat(n,n,(i,j)=>+(i===j));
const mul=(A,B)=>mat(A.length,B[0].length,(i,j)=>A[i].reduce((s,a,k)=>s+a*B[k][j],0));
const kron=(A,B)=>mat(A.length*B.length,A[0].length*B[0].length,(i,j)=>A[Math.floor(i/B.length)][Math.floor(j/B[0].length)]*B[i%B.length][j%B[0].length]);
const pairs=seq(4).flatMap(i=>seq(4).filter(j=>j>i).map(j=>[i,j]));
const triples=seq(4).flatMap(i=>seq(4).filter(j=>j>i).flatMap(j=>seq(4).filter(k=>k>j).map(k=>[i,j,k])));
const perms=[[0,1,2,1],[0,2,1,-1],[1,0,2,-1],[1,2,0,1],[2,0,1,1],[2,1,0,-1]];
const wedge=(R,k)=>k===2?mat(6,6,(i,j)=>R[pairs[i][0]][pairs[j][0]]*R[pairs[i][1]][pairs[j][1]]-R[pairs[i][0]][pairs[j][1]]*R[pairs[i][1]][pairs[j][0]]):mat(4,4,(i,j)=>perms.reduce((s,[a,b,c,sgn])=>s+sgn*R[triples[i][0]][triples[j][a]]*R[triples[i][1]][triples[j][b]]*R[triples[i][2]][triples[j][c]],0));
const sym=(A,k)=>{
 let bas=[];for(let j=0;j<=k;j++)bas.push([...Array(k-j).fill(0),...Array(j).fill(1)]);
 return mat(k+1,k+1,(i,j)=>{let s=0;for(let m=0;m<2**k;m++){let a=seq(k).map(r=>(m>>r)&1);if(a.reduce((u,v)=>u+v,0)!==i)continue;s+=a.reduce((r,e,l)=>mod(r*A[e][bas[j][l]]),1);}return s;});
};
const gens=pairs.map(([i,j])=>{let R=eye(4);R[i][i]=R[j][j]=0;R[i][j]=1;R[j][i]=100;let G=mul(g[i],g[j]);G=mat(4,4,(k,l)=>G[k][l]+ +(k===l));return {R,F:wedge(R,2),W3:wedge(R,3),plus:mat(2,2,(k,l)=>G[k][l]),minus:mat(2,2,(k,l)=>G[k+2][l+2])}});
const inv=x=>{let r=1;for(let k=0;k<99;k++)r=mod(r*x);return r};
function rank(AA){let rows=[];let piv=[];let d=1;for(let r0 of AA){let r=r0.slice();for(let [j,row]of rows){let a=r[j];if(a)r=r.map((v,k)=>mod(v-a*row[k]));}let j=r.findIndex(x=>x);if(j>=0){d=mod(d*r[j]);let a=inv(r[j]);rows.push([j,r.map(x=>mod(x*a))]);piv.push(j);}}return [rows.length,d];}
function hom(out,input,fac=1){let equations=[];let n,m;for(let g of gens){let X=input(g), Y=out(g);n=X.length;m=Y.length;for(let a of seq(m))for(let b of seq(n)){let r=Array(n*m).fill(0);for(let k of seq(n))r[n*a+k]=mod(r[n*a+k]+X[k][b]);for(let l of seq(m))r[n*l+b]=mod(r[n*l+b]-fac*Y[a][l]);equations.push(r);}}let [r,d]=rank(equations);return {variables:n*m,rank:r,nullity:n*m-r,nonzeroMinor:d};}
for(let c of ['plus','minus']){let o=c==='plus'?'minus':'plus';
 let ospin=g=>g[c];let h=[
 ['F opposite',g=>kron(g.F,g[o]),1,0],
 ['F same',g=>kron(g.F,g[c]),1,1],
 ['dF opposite',g=>kron(kron(g.R,g.F),g[o]),1,2],
 ['dF same',g=>kron(kron(g.R,g.F),g[c]),1,0],
 ['wedge3 opposite',g=>kron(g.W3,g[o]),1,1],
 ['triple all same',g=>sym(g[c],3),2,0],
 ['triple one same two opposite',g=>kron(g[c],sym(g[o],2)),2,0],
 ['triple all opposite',g=>sym(g[o],3),2,0],
 ['triple two same one opposite',g=>kron(sym(g[c],2),g[o]),2,0]
 ];
 for(let [name,inp,f,expect]of h){let r=hom(ospin,inp,f);if(r.nullity!==expect||!r.nonzeroMinor)throw Error(name+JSON.stringify(r)); console.log([c,name,r]);}
}
