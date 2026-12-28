// Exact finite integer relative jet exterior-algebra checker.
const eps=(a,b,c)=> a===b||a===c||b===c?0:((a-b)*(b-c)*(c-a)>0?1:-1);
const e=(a,b)=>a===b?0:a===0?1:-1;
const varb=(c,...d)=>"b"+c+d.sort().join(""), varc=(c,...d)=>"c"+c+d.sort().join("");
function add(m,vars,k){if(!k)return;let s=1,odd=vars.filter(v=>v[0]==="c"); for(let i=0;i<odd.length;i++)for(let j=i+1;j<odd.length;j++){if(odd[i]===odd[j])return;if(odd[i]>odd[j])s=-s}let key=vars.slice().sort().join(" ");m.set(key,(m.get(key)||0)+s*k);if(!m.get(key))m.delete(key)}
let T1=new Map(),T2=new Map(),W=new Map();
for(let A=0;A<3;A++)for(let B=0;B<3;B++)for(let C=0;C<3;C++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++)for(let d=0;d<2;d++){
let s=eps(A,B,C)*e(a,b)*e(c,d);add(T1,[varb(A,a),varb(B,b,c),varc(C,d)],s)
add(T2,[varb(A),varb(B,a,c),varc(C,b,d)],s)
}
for(let A=0;A<3;A++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++)for(let d=0;d<2;d++)add(W,[varb(A,a,c),varb(A,b,d)],e(a,b)*e(c,d));
function Q(P){let out=new Map();for(let [key,k] of P){let v=key.split(" "),sg=1;for(let i=0;i<v.length;i++){let A=+v[i][1],d=v[i].slice(2).split("").map(Number),b=v[i][0]==="b";for(let B=0;B<3;B++)for(let C=0;C<3;C++){let s=eps(A,B,C)*k*sg;if(!s)continue;if(b){for(let mask=1;mask<1<<d.length;mask++){let l=d.filter((_,j)=>!(mask>>j&1)),r=d.filter((_,j)=>mask>>j&1);add(out,[...v.slice(0,i),varb(B,...l),varc(C,...r),...v.slice(i+1)],s)}}else {for(let mask=1;mask<(1<<d.length)-1;mask++){let l=d.filter((_,j)=>!(mask>>j&1)),r=d.filter((_,j)=>mask>>j&1);add(out,[...v.slice(0,i),varc(B,...l),varc(C,...r),...v.slice(i+1)],-s/2)}}}if(!b)sg=-sg;}}return out}
let q1=Q(T1),q2=Q(T2),qw=Q(W),err=new Map(qw);for(let [key,c]of T1)add(err,key.split(" "),-4*c);for(let [key,c]of T2)add(err,key.split(" "),2*c);
if(err.size||q1.size!==72||q2.size!==72||q1.get("b101 b2 c10 c21")!==-1||![...q1].every(([k,c])=>q2.get(k)===2*c)||qw.get("b00 b111 c20")!==-4||qw.get("b0 b111 c200")!==-2)throw Error("mismatch");
console.log("PASS Q0W=4T1-2T2; Q0T2=2Q0T1!=0; 72/72 nonzero coefficients");
