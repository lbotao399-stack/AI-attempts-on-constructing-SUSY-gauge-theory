// Exact prime-field rank lower-bound certificate. Two targets N=8,r=4 and N=12,r=6.
// Run in functions.exec JS or Node after defining text(v) to print JSON.
// No probabilistic rank inference; actual integer invariant dimensions by characters.
// Source convention: divided Taylor jets, color bracket [f_i,f_j]=(j-i)f_(i+j-1).
// All integer operations below are within exact Number range (<2^53); DP uses BigInt.
// Prime1000003; trial division by integers 2..1000 verifies primality.
// Scalar projection P_col P_der = product_{l>0}(l(l+1)-F E) at joint weight zero.
// The projector is a nonzero MULTIPLE of invariant projection in Q; all needed factors
// are nonzero mod p. All basis rank checks are against exact character dimensions.
// Integer column elimination mod p proves characteristic-zero ranks at least as large.
const P=1000003;
for(let q=2;q*q<=P;q++)if(P%q===0)throw Error('not prime');
function mod(x){x%=P;return x<0?x+P:x}
function inv(a){let e=P-2,b=1;while(e){if(e&1)b=b*a%P;a=a*a%P;e>>=1}return b}
function add(m,k,v){let x=mod((m.get(k)||0)+v);if(x)m.set(k,x);else m.delete(k)}
function maxkey(m){let k=-1;for(let a of m.keys())if(a>k)k=a;return k}
function insert(piv,v){while(v.size){let k=maxkey(v),s=v.get(k);if(piv.has(k)){for(let [j,c] of piv.get(k))add(v,j,-s*c)}else{let t=inv(s);for(let [j,c] of v)v.set(j,c*t%P);piv.set(k,v);return true}}return false}
function dims(r,j){let a=new Map([["0,0,0,0",1n]]);for(let d=1;d<=j-r+1;d++)for(let b=0;b<=d;b++)for(let u=0;u<3;u++){let B=new Map(a);for(let [k,v] of a){let[n,c,x,y]=k.split(",").map(Number);if(n===r||c+d>j)continue;let w=[n+1,c+d,x+2*u-2,y+d-2*b].join(",");B.set(w,(B.get(w)||0n)+v)}a=B}let cnt=(x,y)=>a.get([r,j,x,y].join(","))||0n;let m=Number(cnt(0,0)-cnt(2,0)-cnt(0,2)+cnt(2,2));return [m,Number(cnt(0,0))]}
function run(r,j){
 let L=[],lookup=new Map;for(let d=1;d<=j;d++)for(let b=0;b<=d;b++)for(let u=0;u<3;u++){let i=L.length;L.push([d,b,u]);lookup.set([d,b,u].join(","),i)}
 function idx(d,b,u){return lookup.get([d,b,u].join(","))}
 let ops=[];
 for(let a=0;a<4;a++)ops[a]=L.map(([d,b,u])=>{if(a===0)return u<2?[idx(d,b,u+1),-(u+1)]:null;if(a===1)return u>0?[idx(d,b,u-1),-(3-u)]:null;if(a===2)return b>0?[idx(d,b-1,u),d-b+1]:null;return b<d?[idx(d,b+1,u),b+1]:null});
 function wedge(w,pos,newletters){let v=w.slice(0,pos).concat(newletters,w.slice(pos+1));if(new Set(v).size!==v.length)return null;let s=1;for(let a=0;a<v.length;a++)for(let b=a+1;b<v.length;b++)if(v[a]>v[b])s=-s;v.sort((a,b)=>a-b);return[v,s]}
 let words=[],wordids=new Map,cache=[];function wordid(w){let s=w.join(",");if(!wordids.has(s)){wordids.set(s,words.length);words.push(w);cache.push([])}return wordids.get(s)}
 function action(id,a){let C=cache[id];if(C[a])return C[a];let w=words[id],v=new Map;for(let p=0;p<w.length;p++){let x=ops[a][w[p]];if(!x)continue;let z=wedge(w,p,[x[0]]);if(z)add(v,wordid(z[0]),z[1]*x[1])}return C[a]=v}
 function apply(v,a){let b=new Map;for(let [id,c] of v)for(let [z,d] of action(id,a))add(b,z,c*d);return b}
 function project(id,rr){let v=new Map([[id,1]]);for(let [a,N] of [[0,rr],[2,j/2]])for(let l=1;l<=N;l++){let z=apply(apply(v,a),a+1);let b=new Map;for(let [x,c] of v)add(b,x,l*(l+1)*c);for(let[x,c]of z)add(b,x,-c);v=b;if(!v.size)return v}return v}

 function partitions(n,c,start=1){if(!n)return c===0?[[]]:[];let a=[];for(let d=start;d*n<=c;d++)for(let rest of partitions(n-1,c-d,d))a.push([d,...rest]);return a}
 let lc=new Map;
 function localchoices(d,k){let key=d+","+k;if(lc.has(key))return lc.get(key);let out=[];let start=idx(d,0,0),end=idx(d,d,2)+1;
 function rec(i,n,x,y,v){if(!n){out.push([x,y,v]);return}for(let z=i;z<=end-n;z++){let [_,b,u]=L[z];rec(z+1,n-1,x+2*u-2,y+d-2*b,v.concat(z))}}
 rec(start,k,0,0,[]);lc.set(key,out);return out}
 function basis(rr){let [want,c0]=dims(rr,j),all=[],sum=0,scalarblocks=0,seenall=0;
 for(let part of partitions(rr,j)){let grouped=[];for(let d of part){let p=grouped[grouped.length-1];if(p&&p[0]===d)p[1]++;else grouped.push([d,1])}
 let maps=grouped.map(([d,k])=>{let choices=localchoices(d,k);let m=new Map;for(let [x,y,v] of choices){let key=x+","+y;m.set(key,(m.get(key)||0n)+1n)}return [choices,m]});
 let H=new Map([["0,0",1n]]);for(let [_,m] of maps){let Z=new Map;for(let [a,c]of H){let[x,y]=a.split(",").map(Number);for(let[b,d]of m){let[u,v]=b.split(",").map(Number),key=[x+u,y+v].join(",");Z.set(key,(Z.get(key)||0n)+c*d)}}H=Z}
 let h=k=>H.get(k)||0n,t=Number(h("0,0")-h("2,0")-h("0,2")+h("2,2"));if(t<0)throw Error("character negative");if(!t)continue;scalarblocks++;sum+=t;let piv=new Map,seen=0,stop=false;
 function rec(g,x,y,v){if(stop)return;if(g===maps.length){if(x||y)return;seen++;insert(piv,project(wordid(v),rr));if(piv.size===t)stop=true;return}for(let[u,z,w]of maps[g][0]){rec(g+1,x+u,y+z,v.concat(w));if(stop)return}}
 rec(0,0,0,[]);seenall+=seen;if(piv.size!==t)throw Error("block invariant "+part+" "+t+" "+piv.size);all.push(...piv.values());}
 text(["basis",rr,j,want,c0,all.length,seenall,scalarblocks]);if(sum!==want||all.length!==want)throw Error("char");
 for(let v of all){if(apply(v,0).size||apply(v,2).size)throw Error("not invariant")}
 return all}
 let splits=L.map(([d,b,u],q)=>{let a=[];for(let dd=1;dd<d;dd++)for(let bb=0;bb<=dd;bb++){let ee=d-dd,ff=b-bb;if(ff<0||ff>ee)continue;for(let i=0;i<3;i++){let k=u+1-i;if(k<0||k>2||k===i)continue;let m=idx(dd,bb,i),n=idx(ee,ff,k);if(m>=n)continue;a.push([m,n,k-i])}}return a});
 function diff(v){let b=new Map;for(let[id,c]of v){let w=words[id];for(let k=0;k<w.length;k++){for(let [m,n,d] of splits[w[k]]){let z=wedge(w,k,[m,n]);if(z)add(b,wordid(z[0]),c*d*z[1]*(k%2?-1:1))}}}return b}
 function rank(b){let p=new Map;for(let v of b){let d=diff(v);if(diff(d).size)throw Error("delta square");if(apply(d,0).size||apply(d,2).size)throw Error("delta not invariant");insert(p,d)}return p.size}
 let a=basis(r-1),b=basis(r);let ri=rank(a),ro=rank(b);text(["r,j,dim,in,out,upper",r,j,b.length,ri,ro,b.length-ri-ro,"words",words.length]);
}

run(4,8);
run(6,12);