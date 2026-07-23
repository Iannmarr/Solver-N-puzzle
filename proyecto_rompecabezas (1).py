import tkinter as tk
from tkinter import messagebox, ttk
import heapq
from collections import deque
import time
import threading
import random
import sys
import gc 

sys.setrecursionlimit(4000) 

def get_tile_manhattan(val, current_idx, n):
    if val == 0: return 0
    goal_r, goal_c = divmod(val - 1, n)
    actual_r, actual_c = divmod(current_idx, n)
    return abs(actual_r - goal_r) + abs(actual_c - goal_c)

def manhattan(tablero, n):
    distancia = 0
    for i, val in enumerate(tablero):
        if val != 0:
            actual_r, actual_c = divmod(i, n)
            objetivo_idx = val - 1
            obj_r, obj_c = divmod(objetivo_idx, n)
            distancia += abs(actual_r - obj_r) + abs(actual_c - obj_c)
    return distancia

def linear_conflict(tablero, n):
    conflicts = 0
    for r in range(n):
        row_vals = []
        for c in range(n):
            v = tablero[r * n + c]
            if v != 0:
                goal_r, goal_c = divmod(v - 1, n)
                if goal_r == r:
                    row_vals.append((c, goal_c))
        for i in range(len(row_vals)):
            for j in range(i + 1, len(row_vals)):
                if row_vals[i][1] > row_vals[j][1]: conflicts += 1
    for c in range(n):
        col_vals = []
        for r in range(n):
            v = tablero[r * n + c]
            if v != 0:
                goal_r, goal_c = divmod(v - 1, n)
                if goal_c == c:
                    col_vals.append((r, goal_r))
        for i in range(len(col_vals)):
            for j in range(i + 1, len(col_vals)):
                if col_vals[i][1] > col_vals[j][1]: conflicts += 1
    return conflicts

def manhattan_plus_linear(tablero, n):
    return manhattan(tablero, n) + 2 * linear_conflict(tablero, n)

class EstadoPuzzle:
    __slots__ = ['tablero', 'n', 'movimiento', 'padre', 'costo_g', 'heuristica_h', 'costo_f', 'pos_cero', 'manhattan_h']

    def __init__(self, tablero, n, movimiento=None, padre=None, costo_g=0, heuristica_val=0, manhattan_h=0):
        self.tablero = tuple(tablero)
        self.n = n
        self.movimiento = movimiento
        self.padre = padre
        self.costo_g = costo_g
        self.heuristica_h = heuristica_val
        self.costo_f = self.costo_g + self.heuristica_h
        self.pos_cero = self.tablero.index(0)
        self.manhattan_h = manhattan_h 

    def __lt__(self, other): return self.costo_f < other.costo_f
    def __eq__(self, other): return self.tablero == other.tablero
    def __hash__(self): return hash(self.tablero)
    def es_objetivo(self):
        objetivo = list(range(1, self.n*self.n)) + [0]
        return self.tablero == tuple(objetivo)
    
    def h_piezas_fuera(self):
        objetivo = list(range(1, self.n*self.n)) + [0]
        count = 0
        for i in range(len(self.tablero)):
            if self.tablero[i] != 0 and self.tablero[i] != objetivo[i]:
                count += 1
        return count

    def obtener_sucesores(self):
        sucesores = []
        x, y = divmod(self.pos_cero, self.n)
        movimientos = [(-1, 0, 'Arriba ⬆️'), (1, 0, 'Abajo ⬇️'), (0, -1, 'Izquierda ⬅️'), (0, 1, 'Derecha ➡️')]
        
        for dx, dy, accion in movimientos:
            nx, ny = x + dx, y + dy
            if 0 <= nx < self.n and 0 <= ny < self.n:
                nuevo_idx_cero = nx * self.n + ny
                nuevo_tablero = list(self.tablero)
                
                nuevo_tablero[self.pos_cero], nuevo_tablero[nuevo_idx_cero] = \
                    nuevo_tablero[nuevo_idx_cero], nuevo_tablero[self.pos_cero]
                
                suc = EstadoPuzzle(nuevo_tablero, self.n, accion, self, self.costo_g + 1)
                sucesores.append(suc)
        return sucesores

class Solucionador:
    def __init__(self, estado_inicial_lista, n):
        self.n = n
        self.estado_inicial = tuple(estado_inicial_lista)
        self.nodos_expandidos = 0
        self.max_frontera = 0
        self._nodes_limit = 100_000_000

    def es_resoluble(self):
        inversiones = 0
        tablero_sin_cero = [x for x in self.estado_inicial if x != 0]
        for i in range(len(tablero_sin_cero)):
            for j in range(i + 1, len(tablero_sin_cero)):
                if tablero_sin_cero[i] > tablero_sin_cero[j]: inversiones += 1
        
        if self.n % 2 != 0: return inversiones % 2 == 0
        else:
            fila_cero = self.estado_inicial.index(0) // self.n
            fila_desde_abajo = self.n - fila_cero
            if fila_desde_abajo % 2 != 0: return inversiones % 2 == 0
            else: return inversiones % 2 != 0

    def _generate_successors_h(self, estado_actual):
        sucesores = []
        x, y = divmod(estado_actual.pos_cero, self.n)
        movimientos = [(-1, 0, 'Arriba ⬆️'), (1, 0, 'Abajo ⬇️'), (0, -1, 'Izquierda ⬅️'), (0, 1, 'Derecha ➡️')]
        
        for dx, dy, accion in movimientos:
            nx, ny = x + dx, y + dy
            if 0 <= nx < self.n and 0 <= ny < self.n:
                nuevo_idx_cero = nx * self.n + ny
                nuevo_tablero = list(estado_actual.tablero)
                moving_tile_val = nuevo_tablero[nuevo_idx_cero]
                
                old_md_tile = get_tile_manhattan(moving_tile_val, nuevo_idx_cero, self.n)
                new_md_tile = get_tile_manhattan(moving_tile_val, estado_actual.pos_cero, self.n)
                delta_md = new_md_tile - old_md_tile
                new_md = estado_actual.manhattan_h + delta_md

                nuevo_tablero[estado_actual.pos_cero], nuevo_tablero[nuevo_idx_cero] = \
                    nuevo_tablero[nuevo_idx_cero], nuevo_tablero[estado_actual.pos_cero]
                new_tablero_tuple = tuple(nuevo_tablero)
                
                new_lc = linear_conflict(new_tablero_tuple, self.n)
                new_h = new_md + 2 * new_lc
                
                suc = EstadoPuzzle(new_tablero_tuple, self.n, accion, estado_actual, estado_actual.costo_g + 1, heuristica_val=new_h, manhattan_h=new_md)
                sucesores.append(suc)
        return sucesores

    def _ida_dfs(self, estado_actual, bound):
        self.nodos_expandidos += 1
        
        if estado_actual.es_objetivo():
            return estado_actual
        
        if estado_actual.costo_f > bound:
            return estado_actual.costo_f 
        
        if self.nodos_expandidos > self._nodes_limit:
            return float('inf') 

        sucesores = self._generate_successors_h(estado_actual)
        
        min_cost = float('inf')
        sucesores.sort(key=lambda s: s.costo_f)
        
        for suc in sucesores:
            if suc.padre and suc.tablero == suc.padre.tablero: continue 
            
            result = self._ida_dfs(suc, bound)
            
            if isinstance(result, EstadoPuzzle):
                return result
            
            min_cost = min(min_cost, result)
            
        return min_cost

    def _ida_star(self):
        start_time = time.time()
        
        start_md = manhattan(self.estado_inicial, self.n) 
        start_h = start_md + 2 * linear_conflict(self.estado_inicial, self.n)
        start_estado = EstadoPuzzle(list(self.estado_inicial), self.n, costo_g=0, heuristica_val=start_h, manhattan_h=start_md)
        
        bound = start_estado.costo_f
        self.nodos_expandidos = 0
        self.max_frontera = 1 

        while bound != float('inf') and self.nodos_expandidos < self._nodes_limit:
            result = self._ida_dfs(start_estado, bound)
            
            if isinstance(result, EstadoPuzzle):
                return self._construir_reporte(result, start_time, is_ida=True) 
            
            bound = result
            
        return None

    def _a_star_misplaced(self):
        start_time = time.time()
        start_h = EstadoPuzzle(list(self.estado_inicial), self.n).h_piezas_fuera()
        start_estado = EstadoPuzzle(list(self.estado_inicial), self.n, heuristica_val=start_h)

        frontera = [start_estado]
        heapq.heapify(frontera)
        visitados = {start_estado.tablero: start_estado.costo_g}
        self.nodos_expandidos = 0
        self.max_frontera = 1

        while frontera:
            estado_actual = heapq.heappop(frontera)
            self.nodos_expandidos += 1
            if self.nodos_expandidos > self._nodes_limit / 5: return None

            if estado_actual.es_objetivo():
                return self._construir_reporte(estado_actual, start_time)

            for suc in estado_actual.obtener_sucesores():
                suc.heuristica_h = suc.h_piezas_fuera()
                suc.costo_f = suc.costo_g + suc.heuristica_h
                
                if suc.tablero not in visitados or suc.costo_g < visitados[suc.tablero]:
                    visitados[suc.tablero] = suc.costo_g
                    heapq.heappush(frontera, suc)

            self.max_frontera = max(self.max_frontera, len(frontera))
        return None

    def _bfs_legacy(self):
        start_time = time.time()
        start = EstadoPuzzle(list(self.estado_inicial), self.n)
        frontera = deque([start])
        visitados = {start.tablero}
        self.nodos_expandidos = 0
        self.max_frontera = 1

        while frontera:
            estado_actual = frontera.popleft()
            self.nodos_expandidos += 1
            if self.nodos_expandidos > self._nodes_limit / 5: return None 

            if estado_actual.es_objetivo():
                return self._construir_reporte(estado_actual, start_time)
            
            for suc in estado_actual.obtener_sucesores():
                if suc.tablero not in visitados:
                    visitados.add(suc.tablero)
                    frontera.append(suc)
                    
            self.max_frontera = max(self.max_frontera, len(frontera))
        return None

    def resolver(self, algoritmo):
        if not self.es_resoluble():
            return None
            
        if algoritmo == 'A* Manhattan':
            return self._ida_star()
        elif algoritmo == 'A* Misplaced':
            return self._a_star_misplaced()
        else:
            return self._bfs_legacy()

    def _construir_reporte(self, estado_final, start_time, is_ida=False):
        camino = []
        temp = estado_final
        while temp:
            camino.append(temp)
            temp = temp.padre
        camino.reverse()
        return {
            'camino': camino,
            'tiempo': time.time() - start_time,
            'nodos_expandidos': self.nodos_expandidos,
            'profundidad': estado_final.costo_g,
            'max_frontera': 1 if is_ida else self.max_frontera
        }
    
class PuzzleApp:
    def __init__(self, root):
        self.root = root
        self.root.title("N-Puzzle")
        self.root.geometry("940x680")
        
        self.n = 3
        self.initial_state = []
        self.current_solution_path = []
        self.animation_step = 0
        self.is_animating = False

        self.main_container = tk.Frame(root)
        self.main_container.pack(fill=tk.BOTH, expand=True)

        self.show_config_screen()

    def show_config_screen(self):
        for widget in self.main_container.winfo_children():
            widget.destroy()

        frame = tk.Frame(self.main_container, padx=20, pady=20)
        frame.pack(expand=True)

        tk.Label(frame, text="Configuración del Puzzle", font=("Arial", 16, "bold")).pack(pady=10)
        tk.Label(frame, text="Tamaño N (ej. 3 para 8-puzzle):").pack(pady=5)
        self.entry_n = tk.Entry(frame); self.entry_n.insert(0,"3"); self.entry_n.pack(pady=5)

        tk.Button(frame, text="🎲 Generar Combinación Aleatoria", command=self.generar_aleatorio, bg="#FFC107").pack(pady=8)
        tk.Label(frame, text="Estado inicial (se llena automáticamente):").pack(pady=5)
        self.entry_state = tk.Entry(frame, width=60); self.entry_state.pack(pady=5)
        self.generar_aleatorio()

        tk.Button(frame, text="COMENZAR", command=self.validate_and_start, bg="#4CAF50", fg="white", width=18).pack(pady=12)


    def generar_aleatorio(self):
        try:
            n_val = int(self.entry_n.get())
            numeros = list(range(n_val * n_val))
            es_valido = False
            attempts = 0
            while not es_valido:
                random.shuffle(numeros)
                temp = Solucionador(numeros, n_val)
                if temp.es_resoluble():
                    es_valido = True
                attempts += 1
                if attempts > 2000:
                    break
            state_str = " ".join(map(str, numeros))
            self.entry_state.delete(0, tk.END)
            self.entry_state.insert(0, state_str)
        except ValueError:
            messagebox.showerror("Error", "Ingresa N válido")

    def validate_and_start(self):
        try:
            n_val = int(self.entry_n.get())
            state_list = [int(x) for x in self.entry_state.get().split()]
            if len(state_list) != n_val*n_val:
                raise ValueError(f"Se requieren {n_val*n_val} números")
            if sorted(state_list) != list(range(n_val*n_val)):
                raise ValueError("Números inválidos")
            self.n = n_val
            self.initial_state = state_list
            self.show_game_screen()
        except Exception as e:
            messagebox.showerror("Error de validación", str(e))
            
    def show_game_screen(self):
        for widget in self.main_container.winfo_children():
            widget.destroy()

        left = tk.Frame(self.main_container, padx=12, pady=12, width=320)
        left.pack(side=tk.LEFT, fill=tk.Y)
        right = tk.Frame(self.main_container, padx=12, pady=12, bg="#333")
        right.pack(side=tk.RIGHT, expand=True, fill=tk.BOTH)

        tk.Button(left, text="⬅ Volver", command=self.show_config_screen).pack(anchor="w")
        tk.Label(left, text="Algoritmo:", font=("Arial",10,"bold")).pack(anchor="w", pady=(10,0))
        
        self.algo_var = tk.StringVar(value="A* Manhattan")
        tk.Radiobutton(left, text="Búsqueda con (Manhattan + LC) [IDA*]", variable=self.algo_var, value="A* Manhattan").pack(anchor="w")
        tk.Radiobutton(left, text="Búsqueda con (Misplaced Tiles)", variable=self.algo_var, value="A* Misplaced").pack(anchor="w")
        tk.Radiobutton(left, text="BFS", variable=self.algo_var, value="BFS").pack(anchor="w")

        self.btn_solve = tk.Button(left, text="▶ RESOLVER", command=self.start_solving_thread, bg="#2196F3", fg="white")
        self.btn_solve.pack(fill=tk.X, pady=10)

        self.lbl_status = tk.Label(left, text="Listo.", fg="gray", wraplength=260); self.lbl_status.pack(pady=6)
        stats = tk.LabelFrame(left, text="Métricas"); stats.pack(fill=tk.X, pady=8)
        self.lbl_time = tk.Label(stats, text="Tiempo: --"); self.lbl_time.pack(anchor="w")
        self.lbl_nodes = tk.Label(stats, text="Nodos: --"); self.lbl_nodes.pack(anchor="w")
        self.lbl_depth = tk.Label(stats, text="Profundidad: --"); self.lbl_depth.pack(anchor="w")

        anim_fr = tk.Frame(left); anim_fr.pack(pady=8)
        self.btn_prev = tk.Button(anim_fr, text="⏪", state=tk.DISABLED, command=lambda: self.manual_step(-1)); self.btn_prev.pack(side=tk.LEFT)
        self.btn_play = tk.Button(anim_fr, text="⏯", state=tk.DISABLED, command=self.toggle_animation); self.btn_play.pack(side=tk.LEFT, padx=6)
        self.btn_next = tk.Button(anim_fr, text="⏩", state=tk.DISABLED, command=lambda: self.manual_step(1)); self.btn_next.pack(side=tk.LEFT)

        self.tiles = []
        self.board_frame = tk.Frame(right, bg="#333"); self.board_frame.pack(expand=True)
        self.tiles = []
        self.create_grid(self.board_frame)
        self.draw_board(self.initial_state)
        self.check_initial_solvability()

    def create_grid(self, parent):
        self.tiles = []
        font_s = 24 if self.n <= 4 else 14
        for r in range(self.n):
            row = []
            for c in range(self.n):
                lbl = tk.Label(parent, text="", width=6, height=3, font=("Helvetica", font_s, "bold"),
                               relief="raised", borderwidth=3)
                lbl.grid(row=r, column=c, padx=3, pady=3)
                row.append(lbl)
            self.tiles.append(row)

    def draw_board(self, state):
        for i, val in enumerate(state):
            r, c = divmod(i, self.n)
            tile = self.tiles[r][c]
            if val == 0:
                tile.config(text="", bg="#555", relief="sunken")
            else:
                blue = max(50, 255 - (val * 10))
                color = f"#a0c0{blue:02x}"
                tile.config(text=str(val), bg=color, fg="black", relief="raised")

    def check_initial_solvability(self):
        sol = Solucionador(self.initial_state, self.n)
        if sol.es_resoluble():
            self.lbl_status.config(text="✅ Configuración válida.", fg="green")
            self.btn_solve.config(state=tk.NORMAL)
        else:
            self.lbl_status.config(text="❌ NO TIENE SOLUCIÓN.", fg="red")
            self.btn_solve.config(state=tk.DISABLED)

    def start_solving_thread(self):
        self.btn_solve.config(state=tk.DISABLED, text="Buscando...")
        self.lbl_status.config(text="Ejecutando algoritmo...", fg="blue")
        t = threading.Thread(target=self.run_solver); t.daemon = True; t.start()

    def run_solver(self):
        sol = Solucionador(self.initial_state, self.n)
        algo = self.algo_var.get()
        res = sol.resolver(algo)
        self.root.after(0, lambda: self.finish_solver(res))

    def finish_solver(self, resultado):
        self.btn_solve.config(state=tk.NORMAL, text="▶ RESOLVER")
        if resultado:
            self.current_solution_path = resultado['camino']
            self.lbl_status.config(text="✅ ¡Solución Encontrada!", fg="green")
            self.lbl_time.config(text=f"Tiempo: {resultado['tiempo']:.4f}s")
            self.lbl_nodes.config(text=f"Nodos: {resultado['nodos_expandidos']}")
            self.lbl_depth.config(text=f"Pasos: {resultado['profundidad']}")
            self.animation_step = 0
            self.btn_prev.config(state=tk.NORMAL); self.btn_play.config(state=tk.NORMAL); self.btn_next.config(state=tk.NORMAL)
            
            if not self.is_animating:
                self.toggle_animation()
        else:
            self.lbl_status.config(text="Error: límite de nodos o sin solución en tiempo/recursos.", fg="red")
            self.lbl_time.config(text="Tiempo: --"); self.lbl_nodes.config(text="Nodos: --"); self.lbl_depth.config(text="--")

        gc.collect() 

    def manual_step(self, delta):
        self.is_animating = False
        new_step = self.animation_step + delta
        if 0 <= new_step < len(self.current_solution_path):
            self.animation_step = new_step
            self.update_visuals_from_step()

    def toggle_animation(self):
        self.is_animating = not self.is_animating
        if self.is_animating:
            self.animate_loop()

    def animate_loop(self):
        if self.is_animating and self.animation_step < len(self.current_solution_path):
            self.update_visuals_from_step()
            self.animation_step += 1
            self.root.after(300, self.animate_loop)
        elif self.animation_step >= len(self.current_solution_path):
            self.is_animating = False

    def update_visuals_from_step(self):
        if 0 <= self.animation_step < len(self.current_solution_path):
            estado = self.current_solution_path[self.animation_step]
            self.draw_board(estado.tablero)
            mov = estado.movimiento if estado.movimiento else "Inicio"
            self.lbl_status.config(text=f"Paso {self.animation_step}/{len(self.current_solution_path)-1}: {mov}")
            
if __name__ == "__main__":
    root = tk.Tk()
    app = PuzzleApp(root)
    root.mainloop()